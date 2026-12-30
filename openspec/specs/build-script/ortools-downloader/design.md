# build-script/ortools-downloader Design

## Context

This document explains how [spec.md](spec.md) is implemented across `Cargo.toml` (`[features]` and optional `[build-dependencies]`), `build_script/downloader.rs`, and `build_script/downloader/{cache,transport,extract}.rs`, and how it coexists with Bazel (`cargo-bazel.lock.json` via `rules_rust 0.76.1`).

The downloader replaces ~110 lines of hand-rolled FIPS 180-4 SHA-256, system `curl`/`tar` subprocesses, and racy PID-based polling lockfiles with idiomatic, minimal Rust crates and Rust 1.89+ `std::fs::File::lock()`. It runs only when `--features download-ortools` is enabled, `build-script/orchestration` leaves skip-C++ mode inactive and passes the target C++ platform support guard, and `ORTOOLS_PREFIX` is unset. See [spec.md](spec.md) for the normative behavioral contract.

## Goals / Non-Goals

**Goals:**
- Zero extra compile-time or Bazel dependency cost when `download-ortools` is disabled (`default = []`, `docs.rs`, Bazel).
- Avoid external CLI tools (`curl`, `tar`) and heavy native C build toolchains (CMake, NASM, OpenSSL, zlib).
- Verify cryptographic SHA-256 integrity in a single streaming pass *before* extracting any archive bytes.
- Guarantee crash-safe concurrent cache population and atomic promotion without stale-lock races or leaked staging directories.

**Non-Goals:**
- `.zip` archive extraction (`zip` crate omitted until Windows support is onboarded).
- Using a `dirs`/`etcetera` crate (~12 lines of `cfg!()` stdlib suffice).
- Using a `hex`/`base16ct` crate (a 4-line lowercase hex formatter suffices; constant-time comparison is unnecessary for public release digests).

## Decisions

### 1. Optional `dep:`-gated `[build-dependencies]`
- **Choice:** Gate `flate2 = "1.2"`, `rustls = "0.23"`, `sha2 = "0.11"`, `tar = "0.4.45"`, `tempfile = "3.27"`, and `ureq = "3.6"` as `optional = true` under `download-ortools = ["dep:..."]`.
- **Rationale:** Explicit `dep:` syntax prevents Cargo from exposing implicit per-crate public features. Verified against `rules_rust 0.76.1` (`crate_universe` runs `cargo metadata --locked` without `--all-features` and skips unactivated optional edges): `cargo-bazel.lock.json` contains zero downloader-exclusive crates (`flate2`, `rustls`, `sha2`, `tar`, `ureq`, `ring`). `tempfile 3.27.0` remains present in `cargo-bazel.lock.json` solely because unconditional build-dep `prost-build 0.13.5` already depends on it.

### 2. `ureq 3.6` + `rustls 0.23` (`ring`) + `platform-verifier`
- **Choice:** Configure `ureq::Agent` with `rustls-no-provider` + `platform-verifier`, explicit `rustls` (`ring`, `std`, `tls12`) installed via `rustls::crypto::ring::default_provider().install_default()` (with a tightly scoped `#[allow(deprecated)]`), explicit `Proxy::try_from_env()`, phase timeouts (`30s` connect, `30s` response headers, `60s` per-read stall), a `1 GiB` `LimitReader` body cap, and 3-attempt exponential backoff (`1s`, `2s`).
- **Rationale:** `ureq 3.6.0` switched its default `rustls` provider from `ring` to `aws-lc-rs`, which introduces CMake/NASM build requirements. Using `ring` requires only the C compiler (`cc`) already required by `cxx-build`. Calling `install_default()` avoids `ureq`'s unstable `unversioned_rustls_crypto_provider` API. `platform-verifier` uses macOS Keychain, Windows CertStore, and Linux system roots so corporate/MITM CAs work seamlessly. Phase timeouts catch stalled transfers without prematurely aborting slow multi-minute downloads.
- **Retry classification:** Inspects `ureq::Error` (including downcasting `LimitReader`'s `io::Error::other(Error::BodyExceedsLimit)`) and filters raw `io::Error` via `is_transient_io_error` (`TimedOut`, `Interrupted`, `UnexpectedEof`, `ConnectionReset`, `ConnectionAborted`, `BrokenPipe`), guaranteeing `BodyExceedsLimit`, non-429 `4xx`, TLS errors, and local disk write failures never retry.
- **Alternatives considered:**
  - `ureq` default (`aws-lc-rs`): rejected for CMake/NASM friction.
  - `reqwest` (blocking): rejected for pulling `tokio`/`hyper` into a build script.
  - `native-tls`: rejected because Linux pulls `openssl-sys`.
  - `minreq` / `curl-sys` / CLI `curl`: rejected for weaker proxy/error handling or native/PATH brittleness.

### 3. Single-pass streaming SHA-256 (`sha2 0.11`) and verify-before-extract
- **Choice:** Wrap `response.body_mut().with_config().limit(MAX_DOWNLOAD_BYTES).reader()` in a small `HashingReader<R>` that updates `sha2::Sha256` during the buffered copy loop to disk, flush/finalize the writer, then compare lowercase hex digests before returning. Delete the destination file immediately on failure or mismatch (never retrying checksum mismatches).
- **Rationale:** `sha2 0.11` (`digest 0.11`) removed `std::io::Write` from hashers, making a `Read` wrapper the cleanest single-pass pattern. Downloading to disk and verifying *before* passing bytes to `flate2`/`tar` prevents unverified/tampered bytes from ever entering the decompression or archive parsers while eliminating the old second 200 MB disk read.

### 4. Pure safe Rust `.tar.gz` extraction (`flate2` `miniz_oxide` + `tar >= 0.4.45`)
- **Choice:** Decompress via `flate2::read::MultiGzDecoder` backed by `rust_backend` (`miniz_oxide`), extract with `tar::Archive` (`>= 0.4.45`, resolving to `0.4.47+`), and explicitly call `archive.set_preserve_permissions(false)`.
- **Rationale:** Zero C compiler dependencies and 100% safe Rust decompression (`miniz_oxide` chosen over `zlib-rs` per scope decision). `MultiGzDecoder` handles concatenated gzip streams identically to GNU/BSD `tar -xzf`. Pinning `tar >= 0.4.45` includes the CVE-2026-33056 / RUSTSEC-2026-0067 symlink-traversal `chmod` fix. `set_preserve_permissions(false)` strips `setuid`/`setgid`/sticky bits while applying `mode & 0o777`, preserving executable `bin/protoc` and relative `.dylib`/`.so` symlinks.

### 5. Host-OS cache root and persistent OS advisory locking (`std::fs::File::lock`)
- **Choice:** Resolve cache root via `ORTOOLS_CACHE_DIR` -> `platform::host_default_cache_dir()` (compile-time `cfg!()`, probed via `tempfile::NamedTempFile::new_in`) -> `$OUT_DIR/ortools-cache`. Guard cache misses with double-checked completion lookup around `std::fs::File::lock()` / `try_lock()` (stabilized in Rust `1.89`, well below MSRV `1.101.0`) on `<cache_root>/<entry>.lock` opened read/write/create without truncate, **never** unlinking `.lock` in `Drop`.
- **Rationale:** Replaces the old polling lockfile that suffered from `LOCK_TIMEOUT (600s) < STALE_LOCK_AGE (900s)`, a TOCTOU unlink race, and blind `Drop` unlinking. OS locks (`flock`/`LockFileEx`) release automatically on crash/`SIGKILL`, and leaving the 0-byte `.lock` file in place prevents Unix inode-replacement races where a second process locks a newly created inode concurrently.

### 6. Same-filesystem staging, symlink guards, and atomic promotion
- **Choice:** Stage downloads, extraction, `.proto` downloads, and `.complete` inside `tempfile::Builder::new().tempdir_in(&cache_root)`. Guard `staging/protos`, both proto paths, and `staging/.complete` with `fs::symlink_metadata` before writing. Clear any stale `entry_dir` via `fs::symlink_metadata` (calling `remove_dir_all` only for real directories and `remove_file` for files/symlinks, including broken symlinks), run `fs::rename(staging.path(), &entry_dir)`, then call `let _ = staging.keep()` (disarming `Drop` cleanup) and re-validate via `load_completed_entry`.
- **Rationale:** Random suffixes prevent container `pid=1` collisions, placing staging inside `cache_root` guarantees same-filesystem atomic rename (no `EXDEV`), preserving the `entry_dir/<strip_prefix>` + `entry_dir/protos` layout stays compatible with existing user caches, and calling `staging.keep()` only *after* `fs::rename` succeeds ensures cleanup runs if rename fails.

## Risks / Trade-offs

- **No URL scheme restriction (`https_only` not enabled)** → `ureq` allows `http://` custom URLs or HTTPS→HTTP redirects; integrity remains enforced by mandatory SHA-256 verification. Enabling `.https_only(true)` is a candidate follow-up if plaintext HTTP mirrors are not required.
- **Bare Linux containers lacking CA certificates** → `platform-verifier` relies on system trust stores; minimal images may need `ca-certificates` installed (or an optional `rustls-webpki-roots` fallback in the Linux PR).
- **`miniz_oxide` decompression speed** → Slightly slower than `zlib-rs` on ~150–200 MB cold-cache downloads, offset by 100% safe Rust and zero extra crates; easily swappable to `zlib-rs` via one feature flag if ever needed.
- **No explicit `fsync` on promoted directory** → `staging.keep()` disarms `TempDir::drop` without calling `fsync`; acceptable for a regenerable build cache, since `.complete` validation detects incomplete entries.
- **Unsanitized `ORTOOLS_VERSION`, `ORTOOLS_CACHE_DIR` write probe, and `protos/` fallback caveat** → Tracked for follow-up hardening (`PLAN_openspec.md` §6): reject unsafe `ORTOOLS_VERSION` path chars, consider returning `Option<(PathBuf, PathBuf)>` for cached protos to restore `rerun-if-changed` on `src/*.proto` and remove duplicate/spurious warnings, and note `extract.rs`'s `fs::read_dir` order is non-deterministic if multiple child directories match.
- **Upstream `rustls` deprecation warning on `ring::default_provider()`** → Suppressed narrowly with `#[allow(deprecated)]` (no post-quantum key exchange in `ring` under `rustls 0.23.49`); revisit if `ring` adds PQC or `aws-lc-rs` drops CMake/NASM requirements.
- **NFS advisory lock limitations** → `flock`/`LockFileEx` assume local filesystem semantics; users on shared NFSv3 mounts can set `ORTOOLS_PREFIX` or per-host `ORTOOLS_CACHE_DIR`.
