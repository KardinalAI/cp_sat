use std::fmt::Write as _;
use std::fs::{self, File};
use std::io::{self, BufWriter, Read, Write};
use std::path::Path;
use std::thread;
use std::time::Duration;

use sha2::{Digest, Sha256};
use ureq::tls::{RootCerts, TlsConfig, TlsProvider};

use crate::BuildResult;

const MAX_DOWNLOAD_BYTES: u64 = 1024 * 1024 * 1024;
const MAX_ATTEMPTS: usize = 3;
const CONNECT_TIMEOUT: Duration = Duration::from_secs(30);
const RECV_RESPONSE_TIMEOUT: Duration = Duration::from_secs(30);
const PER_READ_TIMEOUT: Duration = Duration::from_secs(60);
const COPY_BUF_LEN: usize = 64 * 1024;

pub(crate) fn build_agent() -> ureq::Agent {
    // Intentionally use `ring` instead of `aws-lc-rs` to avoid CMake/NASM build-tool
    // dependencies. `rustls 0.23.49` has no non-deprecated `ring` constructor; revisit
    // if `ring` adds post-quantum support or `aws-lc-rs` drops those build requirements.
    #[allow(deprecated)]
    let _ = rustls::crypto::ring::default_provider().install_default();
    let tls_config = TlsConfig::builder()
        .provider(TlsProvider::Rustls)
        .root_certs(RootCerts::PlatformVerifier)
        .build();

    ureq::Agent::config_builder()
        .tls_config(tls_config)
        .proxy(ureq::Proxy::try_from_env())
        .timeout_connect(Some(CONNECT_TIMEOUT))
        .timeout_recv_response(Some(RECV_RESPONSE_TIMEOUT))
        .timeout_per_read(Some(PER_READ_TIMEOUT))
        .build()
        .new_agent()
}

struct HashingReader<R> {
    inner: R,
    hasher: Sha256,
}

impl<R: Read> Read for HashingReader<R> {
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        let n = self.inner.read(buf)?;
        if n > 0 {
            self.hasher.update(&buf[..n]);
        }
        Ok(n)
    }
}

fn digest_to_hex(bytes: &[u8]) -> String {
    let mut hex = String::with_capacity(bytes.len() * 2);
    for b in bytes {
        let _ = write!(hex, "{b:02x}");
    }
    hex
}

fn is_transient_io_error(err: &io::Error) -> bool {
    matches!(
        err.kind(),
        io::ErrorKind::TimedOut
            | io::ErrorKind::Interrupted
            | io::ErrorKind::UnexpectedEof
            | io::ErrorKind::ConnectionReset
            | io::ErrorKind::ConnectionAborted
            | io::ErrorKind::BrokenPipe
    )
}

fn is_transient_ureq_error(err: &ureq::Error) -> bool {
    match err {
        ureq::Error::Timeout(_) | ureq::Error::ConnectionFailed => true,
        ureq::Error::StatusCode(429 | 500..=599) => true,
        ureq::Error::Io(io_err) => is_transient_io_error(io_err),
        _ => false,
    }
}

enum AttemptError {
    Transient(String),
    Fatal(String),
}

fn download_once(agent: &ureq::Agent, url: &str, dest: &Path) -> Result<String, AttemptError> {
    let mut response = agent.get(url).call().map_err(|err| {
        let msg = format!("HTTP request failed for '{url}': {err}");
        if is_transient_ureq_error(&err) {
            AttemptError::Transient(msg)
        } else {
            AttemptError::Fatal(msg)
        }
    })?;

    let file = File::create(dest).map_err(|err| {
        AttemptError::Fatal(format!(
            "Failed to create download destination '{}': {err}",
            dest.display()
        ))
    })?;
    let mut writer = BufWriter::new(file);

    let body_reader = response
        .body_mut()
        .with_config()
        .limit(MAX_DOWNLOAD_BYTES)
        .reader();
    let mut reader = HashingReader {
        inner: body_reader,
        hasher: Sha256::new(),
    };

    let mut buf = vec![0u8; COPY_BUF_LEN];
    loop {
        match reader.read(&mut buf) {
            Ok(0) => break,
            Ok(n) => writer.write_all(&buf[..n]).map_err(|err| {
                AttemptError::Fatal(format!(
                    "Failed writing downloaded data to '{}': {err}",
                    dest.display()
                ))
            })?,
            Err(err) => {
                let msg = format!("Failed reading response body from '{url}': {err}");
                let retryable = match err.get_ref().and_then(|e| e.downcast_ref::<ureq::Error>()) {
                    Some(ureq_err) => is_transient_ureq_error(ureq_err),
                    None => is_transient_io_error(&err),
                };
                return Err(if retryable {
                    AttemptError::Transient(msg)
                } else {
                    AttemptError::Fatal(msg)
                });
            }
        }
    }

    writer.flush().map_err(|err| {
        AttemptError::Fatal(format!(
            "Failed to flush downloaded file '{}': {err}",
            dest.display()
        ))
    })?;
    writer.into_inner().map_err(|err| {
        AttemptError::Fatal(format!(
            "Failed to finalize downloaded file '{}': {}",
            dest.display(),
            err.error()
        ))
    })?;

    let digest = reader.hasher.finalize();
    Ok(digest_to_hex(digest.as_slice()))
}

pub(crate) fn download_and_verify(
    agent: &ureq::Agent,
    url: &str,
    expected_sha256: &str,
    dest: &Path,
) -> BuildResult<()> {
    let expected = expected_sha256.trim().to_ascii_lowercase();
    let mut actual_sha256 = None;

    for attempt in 1..=MAX_ATTEMPTS {
        match download_once(agent, url, dest) {
            Ok(digest) => {
                actual_sha256 = Some(digest);
                break;
            }
            Err(AttemptError::Transient(_)) if attempt < MAX_ATTEMPTS => {
                let _ = fs::remove_file(dest);
                thread::sleep(Duration::from_secs(1u64 << (attempt - 1)));
            }
            Err(AttemptError::Transient(msg) | AttemptError::Fatal(msg)) => {
                let _ = fs::remove_file(dest);
                return Err(format!("OR-Tools download failed: {msg}"));
            }
        }
    }

    let actual = actual_sha256
        .ok_or_else(|| format!("OR-Tools download failed for '{url}': no attempts completed"))?;

    if actual != expected {
        let _ = fs::remove_file(dest);
        return Err(format!(
            "SHA-256 mismatch for downloaded OR-Tools artifact '{url}':\n  expected: {expected}\n  actual:   {actual}"
        ));
    }

    Ok(())
}
