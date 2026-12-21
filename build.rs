use std::path::{Path, PathBuf};

fn non_empty_env(key: &str) -> Option<String> {
    std::env::var(key).ok().filter(|v| !v.trim().is_empty())
}

fn can_run_target_protoc() -> bool {
    match (std::env::var("HOST"), std::env::var("TARGET")) {
        (Ok(host), Ok(target)) => host == target,
        _ => true,
    }
}

struct ResolvedSdk {
    prefix: PathBuf,
    downloaded_protos: Option<(PathBuf, PathBuf)>,
}

fn resolve_ortools_sdk(skip_cpp: bool) -> Option<ResolvedSdk> {
    if skip_cpp {
        return None;
    }

    if let Some(prefix_str) = non_empty_env("ORTOOLS_PREFIX") {
        let prefix = PathBuf::from(&prefix_str);
        if !prefix.join("include").is_dir() || !prefix.join("lib").is_dir() {
            panic!(
                "ORTOOLS_PREFIX='{}' does not contain expected 'include/' and 'lib/' directories.",
                prefix.display()
            );
        }
        return Some(ResolvedSdk {
            prefix,
            downloaded_protos: None,
        });
    }

    #[cfg(feature = "download-ortools")]
    {
        let downloaded = downloader::ensure_ortools();
        return Some(ResolvedSdk {
            prefix: downloaded.prefix,
            downloaded_protos: Some((
                downloaded.cp_model_proto,
                downloaded.sat_parameters_proto,
            )),
        });
    }

    #[cfg(not(feature = "download-ortools"))]
    {
        let default_prefix = PathBuf::from("/opt/ortools");
        if !default_prefix.join("include").is_dir() {
            println!(
                "cargo:warning=ORTOOLS_PREFIX is not set and /opt/ortools/include was not found. \
                 If compilation fails, set ORTOOLS_PREFIX=/path/to/ortools or build with \
                 `--features download-ortools`."
            );
        }
        Some(ResolvedSdk {
            prefix: default_prefix,
            downloaded_protos: None,
        })
    }
}

fn resolve_proto_paths(sdk: Option<&ResolvedSdk>) -> (PathBuf, PathBuf, PathBuf) {
    if let (Some(cp), Some(sp)) = (
        non_empty_env("ORTOOLS_CP_MODEL_PROTO"),
        non_empty_env("ORTOOLS_SAT_PARAMETERS_PROTO"),
    ) {
        let cp_path = PathBuf::from(cp);
        let sp_path = PathBuf::from(sp);
        let include_dir = cp_path
            .parent()
            .expect("ORTOOLS_CP_MODEL_PROTO must have a parent directory")
            .to_path_buf();
        return (cp_path, sp_path, include_dir);
    }

    if let Some((cp_path, sp_path)) = sdk.and_then(|s| s.downloaded_protos.as_ref()) {
        let include_dir = cp_path
            .parent()
            .expect("downloaded cp_model.proto must have a parent directory")
            .to_path_buf();
        return (cp_path.clone(), sp_path.clone(), include_dir);
    }

    (
        PathBuf::from("src/cp_model.proto"),
        PathBuf::from("src/sat_parameters.proto"),
        PathBuf::from("src"),
    )
}

fn emit_rerun_directives() {
    println!("cargo:rerun-if-changed=src/ffi.rs");
    println!("cargo:rerun-if-changed=src/cp-sat-wrapper.h");
    println!("cargo:rerun-if-changed=src/cp-sat-wrapper.cc");
    for env_key in [
        "BAZEL_SKIP_CPP",
        "DOCS_RS",
        "ORTOOLS_ARCHIVE_SHA256",
        "ORTOOLS_ARCHIVE_STRIP_PREFIX",
        "ORTOOLS_ARCHIVE_URL",
        "ORTOOLS_CACHE_DIR",
        "ORTOOLS_CP_MODEL_PROTO",
        "ORTOOLS_PREFIX",
        "ORTOOLS_SAT_PARAMETERS_PROTO",
        "ORTOOLS_VERSION",
        "PROTOC",
    ] {
        println!("cargo:rerun-if-env-changed={env_key}");
    }
}

fn compile_cpp_and_link(ortools_prefix: &Path) {
    let ortools_include_dir = ortools_prefix.join("include");
    let ortools_lib_dir = ortools_prefix.join("lib");

    let mut build = cxx_build::bridge("src/ffi.rs");
    build
        .cpp(true)
        .std("c++20")
        .define("OR_PROTO_DLL", "")
        .define("USE_BOP", None)
        .define("USE_CBC", None)
        .define("USE_CLP", None)
        .define("USE_GLOP", None)
        .define("USE_HIGHS", None)
        .define("USE_MATH_OPT", None)
        .define("USE_PDLP", None)
        .define("USE_SCIP", None)
        .file("src/cp-sat-wrapper.cc");
    if build.get_compiler().is_like_msvc() {
        build.include(&ortools_include_dir);
    } else {
        build.flag("-isystem").flag(&ortools_include_dir);
    }
    build.compile("cp_sat_wrapper");

    // OR-Tools <= 9.11 bundles static libprotobuf.a; 9.12+ ships separated dylibs.
    if ortools_lib_dir.join("libprotobuf.a").exists() {
        println!("cargo:rustc-link-lib=static=protobuf");
    } else {
        println!("cargo:rustc-link-lib=dylib=protobuf");
        for absl_lib in ["absl_raw_hash_set", "absl_raw_logging_internal"] {
            if ortools_lib_dir.join(format!("lib{absl_lib}.dylib")).exists()
                || ortools_lib_dir.join(format!("lib{absl_lib}.so")).exists()
            {
                println!("cargo:rustc-link-lib=dylib={absl_lib}");
            }
        }
    }
    println!("cargo:rustc-link-lib=dylib=ortools");
    println!("cargo:rustc-link-search=native={}", ortools_lib_dir.display());
    println!("cargo:rustc-link-arg=-Wl,-rpath,{}", ortools_lib_dir.display());
}

fn main() {
    emit_rerun_directives();

    let skip_cpp = std::env::var_os("DOCS_RS").is_some()
        || std::env::var_os("BAZEL_SKIP_CPP").is_some();

    let sdk = resolve_ortools_sdk(skip_cpp);
    let (cp_model_proto, sat_parameters_proto, proto_include_dir) =
        resolve_proto_paths(sdk.as_ref());

    // Only emit file-level rerun watches for workspace-local .proto paths, not cached SDK paths.
    if cp_model_proto.is_relative() {
        println!("cargo:rerun-if-changed={}", cp_model_proto.display());
    }
    if sat_parameters_proto.is_relative() {
        println!("cargo:rerun-if-changed={}", sat_parameters_proto.display());
    }

    let mut prost_cfg = prost_build::Config::new();
    if non_empty_env("PROTOC").is_none() && can_run_target_protoc() {
        if let Some(sdk_ref) = sdk.as_ref() {
            let bundled_protoc = sdk_ref.prefix.join("bin").join("protoc");
            if bundled_protoc.is_file() {
                prost_cfg.protoc_executable(bundled_protoc);
            }
        }
    }

    prost_cfg
        .compile_protos(&[&cp_model_proto, &sat_parameters_proto], &[&proto_include_dir])
        .expect("Failed to compile CP-SAT .proto definitions");

    if let Some(sdk_ref) = sdk.as_ref() {
        compile_cpp_and_link(&sdk_ref.prefix);
    }
}

#[cfg(feature = "download-ortools")]
mod downloader {
    use std::fs::{self, File, OpenOptions};
    use std::io::{self, Read, Write};
    use std::path::{Path, PathBuf};
    use std::process::Command;
    use std::thread;
    use std::time::{Duration, SystemTime};

    use super::non_empty_env;

    const DEFAULT_ORTOOLS_VERSION: &str = "9.15";
    const COMPLETE_MARKER: &str = ".complete";
    const LOCK_TIMEOUT: Duration = Duration::from_secs(600);
    const STALE_LOCK_AGE: Duration = Duration::from_secs(900);

    pub struct DownloadedOrtools {
        pub prefix: PathBuf,
        pub cp_model_proto: PathBuf,
        pub sat_parameters_proto: PathBuf,
    }

    struct ReleaseSpec {
        version: &'static str,
        target_os: &'static str,
        target_arch: &'static str,
        archive_url: &'static str,
        archive_sha256: &'static str,
        strip_prefix: &'static str,
        cp_model_proto_url: &'static str,
        cp_model_proto_sha256: &'static str,
        sat_parameters_proto_url: &'static str,
        sat_parameters_proto_sha256: &'static str,
    }

    // Verified release catalog kept in lockstep with `extensions.bzl`.
    const CATALOG: &[ReleaseSpec] = &[
        ReleaseSpec {
            version: "9.11",
            target_os: "macos",
            target_arch: "aarch64",
            archive_url: "https://github.com/google/or-tools/releases/download/v9.11/or-tools_arm64_macOS-14.6.1_cpp_v9.11.4210.tar.gz",
            archive_sha256: "a106668eb1975c1672874ef24b4f8e2e56669467a63349e5ea8ef5419814c31b",
            strip_prefix: "or-tools_arm64_macOS-14.6.1_cpp_v9.11.4210",
            cp_model_proto_url: "https://raw.githubusercontent.com/google/or-tools/v9.11/ortools/sat/cp_model.proto",
            cp_model_proto_sha256: "c46475b963d189b5b32356f34571b952ed4f98430e08245e884f8132d05874aa",
            sat_parameters_proto_url: "https://raw.githubusercontent.com/google/or-tools/v9.11/ortools/sat/sat_parameters.proto",
            sat_parameters_proto_sha256: "e0671dfdebd10d04441bcdf175465c09950a6e6aeb71ef32c4a59313ada10af5",
        },
        ReleaseSpec {
            version: "9.12",
            target_os: "macos",
            target_arch: "aarch64",
            archive_url: "https://github.com/google/or-tools/releases/download/v9.12/or-tools_arm64_macOS-15.3.1_cpp_v9.12.4544.tar.gz",
            archive_sha256: "02f89e54bd8d86e6e069f843aeed10a444ff329052e5a7fd732c5e4ec4f845fb",
            strip_prefix: "or-tools_arm64_macOS-15.3.1_cpp_v9.12.4544",
            cp_model_proto_url: "https://raw.githubusercontent.com/google/or-tools/v9.12/ortools/sat/cp_model.proto",
            cp_model_proto_sha256: "661368b3b65161490b33a7c7391c6c02b19af5acfe50cdb44cda1a6562927ea1",
            sat_parameters_proto_url: "https://raw.githubusercontent.com/google/or-tools/v9.12/ortools/sat/sat_parameters.proto",
            sat_parameters_proto_sha256: "724c0cd97abe2e196e3d34ef7ec4e4f0644b48aa5d933140a3b66e3ffee908b7",
        },
        ReleaseSpec {
            version: "9.13",
            target_os: "macos",
            target_arch: "aarch64",
            archive_url: "https://github.com/google/or-tools/releases/download/v9.13/or-tools_arm64_macOS-15.5_cpp_v9.13.4784.tar.gz",
            archive_sha256: "9d1911f038031623e761ffb3cd31f60a533c0910c334bf6543d7b0ae6b75e077",
            strip_prefix: "or-tools_arm64_macOS-15.5_cpp_v9.13.4784",
            cp_model_proto_url: "https://raw.githubusercontent.com/google/or-tools/v9.13/ortools/sat/cp_model.proto",
            cp_model_proto_sha256: "6f4081e16c00f2ae48affdbca6448e74115a117d8fa70d5cbd968fb81b38f756",
            sat_parameters_proto_url: "https://raw.githubusercontent.com/google/or-tools/v9.13/ortools/sat/sat_parameters.proto",
            sat_parameters_proto_sha256: "632c8425394710255ae29f82ea5027ae335a916b7c6db39cce07250e84735d76",
        },
        ReleaseSpec {
            version: "9.14",
            target_os: "macos",
            target_arch: "aarch64",
            archive_url: "https://github.com/google/or-tools/releases/download/v9.14/or-tools_arm64_macOS-15.5_cpp_v9.14.6206.tar.gz",
            archive_sha256: "7dd3fc35acc74a85f44e39099dcc2caa698d7a99e659e8d8456ce25bafe4a63b",
            strip_prefix: "or-tools_arm64_macOS-15.5_cpp_v9.14.6206",
            cp_model_proto_url: "https://raw.githubusercontent.com/google/or-tools/v9.14/ortools/sat/cp_model.proto",
            cp_model_proto_sha256: "6f4081e16c00f2ae48affdbca6448e74115a117d8fa70d5cbd968fb81b38f756",
            sat_parameters_proto_url: "https://raw.githubusercontent.com/google/or-tools/v9.14/ortools/sat/sat_parameters.proto",
            sat_parameters_proto_sha256: "632c8425394710255ae29f82ea5027ae335a916b7c6db39cce07250e84735d76",
        },
        ReleaseSpec {
            version: "9.15",
            target_os: "macos",
            target_arch: "aarch64",
            archive_url: "https://github.com/google/or-tools/releases/download/v9.15/or-tools_arm64_macOS-26.2_cpp_v9.15.6755.tar.gz",
            archive_sha256: "de0400a45939a66ee13cd8360c230e830fc5e03a6ed5a8a8b60f58a39e4a67bc",
            strip_prefix: "or-tools_arm64_macOS-26.2_cpp_v9.15.6755",
            cp_model_proto_url: "https://raw.githubusercontent.com/google/or-tools/v9.15/ortools/sat/cp_model.proto",
            cp_model_proto_sha256: "c967180600fab5db4fc8b7477fef56c3c6d3c0714b1f0355697f96d147f77d96",
            sat_parameters_proto_url: "https://raw.githubusercontent.com/google/or-tools/v9.15/ortools/sat/sat_parameters.proto",
            sat_parameters_proto_sha256: "9a5e08486a63414191870bd9953f9e561af221e165654913a33662bf1b674308",
        },
    ];

    fn normalize_version(raw: &str) -> &str {
        let trimmed = raw.trim().strip_prefix('v').unwrap_or(raw.trim());
        match trimmed {
            "9.11.4210" => "9.11",
            "9.12.4544" => "9.12",
            "9.13.4784" => "9.13",
            "9.14.6206" => "9.14",
            "9.15.6755" => "9.15",
            other => other,
        }
    }

    struct ResolvedDownloadSpec {
        version_label: String,
        archive_url: String,
        archive_sha256: String,
        strip_prefix: Option<String>,
        proto_downloads: Option<ProtoDownloads>,
    }

    struct ProtoDownloads {
        cp_model_url: String,
        cp_model_sha256: String,
        sat_parameters_url: String,
        sat_parameters_sha256: String,
    }

    fn resolve_download_spec() -> ResolvedDownloadSpec {
        let target_os = std::env::var("CARGO_CFG_TARGET_OS").unwrap_or_default();
        let target_arch = std::env::var("CARGO_CFG_TARGET_ARCH").unwrap_or_default();
        let raw_version =
            non_empty_env("ORTOOLS_VERSION").unwrap_or_else(|| DEFAULT_ORTOOLS_VERSION.to_string());
        let norm_version = normalize_version(&raw_version);

        let catalog_entry = CATALOG.iter().find(|entry| {
            entry.version == norm_version
                && entry.target_os == target_os
                && entry.target_arch == target_arch
        });

        let custom_url = non_empty_env("ORTOOLS_ARCHIVE_URL");
        let custom_sha256 = non_empty_env("ORTOOLS_ARCHIVE_SHA256");
        let custom_strip_prefix = non_empty_env("ORTOOLS_ARCHIVE_STRIP_PREFIX");

        if let Some(archive_url) = custom_url {
            let archive_sha256 = custom_sha256
                .expect(
                    "ORTOOLS_ARCHIVE_SHA256 must be provided when ORTOOLS_ARCHIVE_URL is set.",
                )
                .to_ascii_lowercase();
            let proto_downloads = catalog_entry.map(|entry| ProtoDownloads {
                cp_model_url: entry.cp_model_proto_url.to_string(),
                cp_model_sha256: entry.cp_model_proto_sha256.to_string(),
                sat_parameters_url: entry.sat_parameters_proto_url.to_string(),
                sat_parameters_sha256: entry.sat_parameters_proto_sha256.to_string(),
            });
            return ResolvedDownloadSpec {
                version_label: norm_version.to_string(),
                archive_url,
                archive_sha256,
                strip_prefix: custom_strip_prefix
                    .or_else(|| catalog_entry.map(|e| e.strip_prefix.to_string())),
                proto_downloads,
            };
        }

        let entry = catalog_entry.unwrap_or_else(|| {
            panic!(
                "No preconfigured OR-Tools release found for version='{raw_version}', \
                 target_os='{target_os}', target_arch='{target_arch}'. \
                 Currently cataloged by `download-ortools`: macos/aarch64 (versions 9.11..=9.15). \
                 Set ORTOOLS_PREFIX=/path/to/ortools or override ORTOOLS_ARCHIVE_URL + ORTOOLS_ARCHIVE_SHA256."
            )
        });

        ResolvedDownloadSpec {
            version_label: entry.version.to_string(),
            archive_url: entry.archive_url.to_string(),
            archive_sha256: entry.archive_sha256.to_string(),
            strip_prefix: Some(
                custom_strip_prefix.unwrap_or_else(|| entry.strip_prefix.to_string()),
            ),
            proto_downloads: Some(ProtoDownloads {
                cp_model_url: entry.cp_model_proto_url.to_string(),
                cp_model_sha256: entry.cp_model_proto_sha256.to_string(),
                sat_parameters_url: entry.sat_parameters_proto_url.to_string(),
                sat_parameters_sha256: entry.sat_parameters_proto_sha256.to_string(),
            }),
        }
    }

    fn is_writable_cache_dir(dir: &Path) -> bool {
        if fs::create_dir_all(dir).is_err() {
            return false;
        }
        let probe = dir.join(format!(".write-probe-{}", std::process::id()));
        match OpenOptions::new().write(true).create(true).truncate(true).open(&probe) {
            Ok(_) => {
                let _ = fs::remove_file(&probe);
                true
            }
            Err(_) => false,
        }
    }

    fn select_cache_root() -> PathBuf {
        if let Some(explicit) = non_empty_env("ORTOOLS_CACHE_DIR") {
            let dir = PathBuf::from(explicit);
            fs::create_dir_all(&dir).unwrap_or_else(|err| {
                panic!(
                    "Failed to create ORTOOLS_CACHE_DIR='{}': {err}",
                    dir.display()
                )
            });
            return dir;
        }

        let target_os = std::env::var("CARGO_CFG_TARGET_OS").unwrap_or_default();
        let user_cache = if target_os == "macos" {
            non_empty_env("HOME").map(|h| PathBuf::from(h).join("Library/Caches/cp_sat/ortools"))
        } else {
            non_empty_env("XDG_CACHE_HOME")
                .map(|x| PathBuf::from(x).join("cp_sat/ortools"))
                .or_else(|| non_empty_env("HOME").map(|h| PathBuf::from(h).join(".cache/cp_sat/ortools")))
        };

        if let Some(dir) = user_cache {
            if is_writable_cache_dir(&dir) {
                return dir;
            }
        }

        let fallback = PathBuf::from(std::env::var("OUT_DIR").expect("OUT_DIR must be set"))
            .join("ortools-cache");
        fs::create_dir_all(&fallback).unwrap_or_else(|err| {
            panic!(
                "Failed to create fallback OR-Tools cache directory '{}': {err}",
                fallback.display()
            )
        });
        fallback
    }

    struct FileLockGuard {
        path: PathBuf,
    }

    impl Drop for FileLockGuard {
        fn drop(&mut self) {
            let _ = fs::remove_file(&self.path);
        }
    }

    fn acquire_lock(lock_path: &Path) -> FileLockGuard {
        let start = SystemTime::now();
        loop {
            match OpenOptions::new()
                .write(true)
                .create_new(true)
                .open(lock_path)
            {
                Ok(mut file) => {
                    let _ = writeln!(file, "pid={}", std::process::id());
                    return FileLockGuard {
                        path: lock_path.to_path_buf(),
                    };
                }
                Err(err) if err.kind() == io::ErrorKind::AlreadyExists => {
                    if let Ok(meta) = fs::metadata(lock_path) {
                        if let Ok(modified) = meta.modified() {
                            if SystemTime::now()
                                .duration_since(modified)
                                .unwrap_or(Duration::ZERO)
                                > STALE_LOCK_AGE
                            {
                                let _ = fs::remove_file(lock_path);
                                continue;
                            }
                        }
                    }
                    if SystemTime::now()
                        .duration_since(start)
                        .unwrap_or(Duration::ZERO)
                        > LOCK_TIMEOUT
                    {
                        panic!(
                            "Timed out waiting for OR-Tools download lock '{}'. \
                             Remove the lock file if a previous build crashed.",
                            lock_path.display()
                        );
                    }
                    thread::sleep(Duration::from_millis(250));
                }
                Err(err) => {
                    panic!(
                        "Failed to acquire OR-Tools cache lock '{}': {err}",
                        lock_path.display()
                    );
                }
            }
        }
    }

    fn load_completed_entry(entry_dir: &Path) -> Option<DownloadedOrtools> {
        let marker_path = entry_dir.join(COMPLETE_MARKER);
        let rel_prefix = fs::read_to_string(marker_path).ok()?;
        let prefix = entry_dir.join(rel_prefix.trim());
        if !prefix.join("include").is_dir() || !prefix.join("lib").is_dir() {
            return None;
        }
        let cp_proto = entry_dir.join("protos/cp_model.proto");
        let sp_proto = entry_dir.join("protos/sat_parameters.proto");
        let (cp_model_proto, sat_parameters_proto) = if cp_proto.is_file() && sp_proto.is_file() {
            (cp_proto, sp_proto)
        } else {
            (
                PathBuf::from("src/cp_model.proto"),
                PathBuf::from("src/sat_parameters.proto"),
            )
        };
        Some(DownloadedOrtools {
            prefix,
            cp_model_proto,
            sat_parameters_proto,
        })
    }

    // Isolated HTTP download backend (currently system `curl`, swappable later).
    fn download_url_to_file(url: &str, dest: &Path) -> Result<(), String> {
        let output = Command::new("curl")
            .args([
                "-f",
                "-s",
                "-S",
                "-L",
                "--retry",
                "3",
                "--connect-timeout",
                "30",
                "-o",
            ])
            .arg(dest)
            .arg(url)
            .output()
            .map_err(|err| format!("failed to invoke `curl` (is curl installed on PATH?): {err}"))?;

        if !output.status.success() {
            let stderr = String::from_utf8_lossy(&output.stderr);
            return Err(format!(
                "`curl` exited with {} while downloading {url}: {}",
                output.status,
                stderr.trim()
            ));
        }
        if !dest.is_file() {
            return Err(format!(
                "`curl` exited 0 for {url}, but output file '{}' was not created (network or filesystem access may be restricted)",
                dest.display()
            ));
        }
        Ok(())
    }

    // Isolated `.tar.gz` extraction backend (currently system `tar`, swappable later).
    fn extract_tar_gz(archive: &Path, dest_dir: &Path) -> Result<(), String> {
        let output = Command::new("tar")
            .arg("-xzf")
            .arg(archive)
            .arg("-C")
            .arg(dest_dir)
            .output()
            .map_err(|err| format!("failed to invoke `tar` (is tar installed on PATH?): {err}"))?;

        if !output.status.success() {
            let stderr = String::from_utf8_lossy(&output.stderr);
            return Err(format!(
                "`tar` exited with {} while extracting '{}': {}",
                output.status,
                archive.display(),
                stderr.trim()
            ));
        }
        Ok(())
    }

    fn download_and_verify(url: &str, expected_sha256: &str, dest: &Path) {
        download_url_to_file(url, dest).unwrap_or_else(|err| panic!("OR-Tools download failed: {err}"));
        let actual = sha256_file(dest).unwrap_or_else(|err| {
            panic!(
                "Failed to read downloaded file '{}' for SHA-256 verification: {err}",
                dest.display()
            )
        });
        let expected = expected_sha256.trim().to_ascii_lowercase();
        if actual != expected {
            let _ = fs::remove_file(dest);
            panic!(
                "SHA-256 mismatch for downloaded OR-Tools artifact '{url}':\n  expected: {expected}\n  actual:   {actual}"
            );
        }
    }

    fn detect_extracted_prefix(staging_dir: &Path, configured_strip_prefix: Option<&str>) -> String {
        if let Some(rel) = configured_strip_prefix {
            let candidate = staging_dir.join(rel);
            if candidate.join("include").is_dir() && candidate.join("lib").is_dir() {
                return rel.to_string();
            }
        }
        if staging_dir.join("include").is_dir() && staging_dir.join("lib").is_dir() {
            return ".".to_string();
        }
        if let Ok(entries) = fs::read_dir(staging_dir) {
            for entry in entries.flatten() {
                let path = entry.path();
                if path.is_dir() && path.join("include").is_dir() && path.join("lib").is_dir() {
                    if let Some(name) = path.file_name().and_then(|n| n.to_str()) {
                        return name.to_string();
                    }
                }
            }
        }
        panic!(
            "Extracted OR-Tools archive in '{}' did not contain expected 'include/' and 'lib/' directories.",
            staging_dir.display()
        );
    }

    struct StagingDirGuard {
        path: PathBuf,
        committed: bool,
    }

    impl Drop for StagingDirGuard {
        fn drop(&mut self) {
            if !self.committed {
                let _ = fs::remove_dir_all(&self.path);
            }
        }
    }

    pub fn ensure_ortools() -> DownloadedOrtools {
        let spec = resolve_download_spec();
        let target_os = std::env::var("CARGO_CFG_TARGET_OS").unwrap_or_default();
        let target_arch = std::env::var("CARGO_CFG_TARGET_ARCH").unwrap_or_default();
        let short_hash: String = spec.archive_sha256.chars().take(12).collect();

        let cache_root = select_cache_root();
        let entry_name = format!(
            "v{}-{target_os}-{target_arch}-{short_hash}",
            spec.version_label
        );
        let entry_dir = cache_root.join(&entry_name);

        if let Some(existing) = load_completed_entry(&entry_dir) {
            return existing;
        }

        let lock_path = cache_root.join(format!("{entry_name}.lock"));
        let _lock = acquire_lock(&lock_path);

        if let Some(existing) = load_completed_entry(&entry_dir) {
            return existing;
        }

        let staging_dir = cache_root.join(format!(".{entry_name}.staging-{}", std::process::id()));
        if staging_dir.exists() {
            let _ = fs::remove_dir_all(&staging_dir);
        }
        fs::create_dir_all(&staging_dir).unwrap_or_else(|err| {
            panic!(
                "Failed to create staging directory '{}': {err}",
                staging_dir.display()
            )
        });
        let mut staging_guard = StagingDirGuard {
            path: staging_dir.clone(),
            committed: false,
        };

        let archive_file = staging_dir.join("ortools.tar.gz");
        download_and_verify(&spec.archive_url, &spec.archive_sha256, &archive_file);
        extract_tar_gz(&archive_file, &staging_dir)
            .unwrap_or_else(|err| panic!("OR-Tools extraction failed: {err}"));
        let _ = fs::remove_file(&archive_file);

        let rel_prefix = detect_extracted_prefix(&staging_dir, spec.strip_prefix.as_deref());

        if let Some(protos) = &spec.proto_downloads {
            let protos_dir = staging_dir.join("protos");
            fs::create_dir_all(&protos_dir).expect("Failed to create staging protos directory");
            download_and_verify(
                &protos.cp_model_url,
                &protos.cp_model_sha256,
                &protos_dir.join("cp_model.proto"),
            );
            download_and_verify(
                &protos.sat_parameters_url,
                &protos.sat_parameters_sha256,
                &protos_dir.join("sat_parameters.proto"),
            );
        }

        fs::write(staging_dir.join(COMPLETE_MARKER), format!("{rel_prefix}\n"))
            .expect("Failed to write OR-Tools cache completion marker");

        if entry_dir.exists() {
            let _ = fs::remove_dir_all(&entry_dir);
        }
        fs::rename(&staging_dir, &entry_dir).unwrap_or_else(|err| {
            panic!(
                "Failed to finalize OR-Tools cache directory '{}' -> '{}': {err}",
                staging_dir.display(),
                entry_dir.display()
            )
        });
        staging_guard.committed = true;

        load_completed_entry(&entry_dir)
            .expect("Newly extracted OR-Tools cache entry failed validation")
    }

    // Dependency-free streaming FIPS 180-4 SHA-256 implementation.
    const K: [u32; 64] = [
        0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4,
        0xab1c5ed5, 0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe,
        0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f,
        0x4a7484aa, 0x5cb0a9dc, 0x76f988da, 0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7,
        0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967, 0x27b70a85, 0x2e1b2138, 0x4d2c6dfc,
        0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b,
        0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070, 0x19a4c116,
        0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
        0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7,
        0xc67178f2,
    ];

    fn compress_block(state: &mut [u32; 8], block: &[u8; 64]) {
        let mut w = [0u32; 64];
        for (i, chunk) in block.chunks_exact(4).enumerate() {
            w[i] = u32::from_be_bytes([chunk[0], chunk[1], chunk[2], chunk[3]]);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16]
                .wrapping_add(s0)
                .wrapping_add(w[i - 7])
                .wrapping_add(s1);
        }

        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut h] = *state;
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let temp1 = h
                .wrapping_add(s1)
                .wrapping_add(ch)
                .wrapping_add(K[i])
                .wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let temp2 = s0.wrapping_add(maj);

            h = g;
            g = f;
            f = e;
            e = d.wrapping_add(temp1);
            d = c;
            c = b;
            b = a;
            a = temp1.wrapping_add(temp2);
        }

        state[0] = state[0].wrapping_add(a);
        state[1] = state[1].wrapping_add(b);
        state[2] = state[2].wrapping_add(c);
        state[3] = state[3].wrapping_add(d);
        state[4] = state[4].wrapping_add(e);
        state[5] = state[5].wrapping_add(f);
        state[6] = state[6].wrapping_add(g);
        state[7] = state[7].wrapping_add(h);
    }

    fn sha256_file(path: &Path) -> io::Result<String> {
        let mut file = File::open(path)?;
        let mut state: [u32; 8] = [
            0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab,
            0x5be0cd19,
        ];
        let mut total_bytes: u64 = 0;
        let mut block = [0u8; 64];
        let mut block_len = 0usize;
        let mut read_buf = [0u8; 65536];

        loop {
            let n = file.read(&mut read_buf)?;
            if n == 0 {
                break;
            }
            total_bytes += n as u64;
            let mut offset = 0usize;
            while offset < n {
                let take = (64 - block_len).min(n - offset);
                block[block_len..block_len + take]
                    .copy_from_slice(&read_buf[offset..offset + take]);
                block_len += take;
                offset += take;
                if block_len == 64 {
                    compress_block(&mut state, &block);
                    block_len = 0;
                }
            }
        }

        block[block_len] = 0x80;
        block_len += 1;
        if block_len > 56 {
            block[block_len..64].fill(0);
            compress_block(&mut state, &block);
            block_len = 0;
        }
        block[block_len..56].fill(0);
        block[56..64].copy_from_slice(&(total_bytes * 8).to_be_bytes());
        compress_block(&mut state, &block);

        let mut hex = String::with_capacity(64);
        for word in state {
            use std::fmt::Write as _;
            let _ = write!(hex, "{word:08x}");
        }
        Ok(hex)
    }
}
