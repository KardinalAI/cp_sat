use std::path::PathBuf;

use crate::BuildResult;

pub(crate) struct TargetPlatform {
    pub os: String,
    pub arch: String,
    pub env: String,
}

impl TargetPlatform {
    pub(crate) fn from_cargo_env() -> Self {
        Self {
            os: std::env::var("CARGO_CFG_TARGET_OS").unwrap_or_default(),
            arch: std::env::var("CARGO_CFG_TARGET_ARCH").unwrap_or_default(),
            env: std::env::var("CARGO_CFG_TARGET_ENV").unwrap_or_default(),
        }
    }

    pub(crate) fn ensure_cpp_supported(&self) -> BuildResult<()> {
        if self.os == "windows" {
            return Err(format!(
                "Building cp_sat C++ bindings for target OS '{}' ({}/{}) is not yet supported: \
                 Windows MSVC linking and runtime DLL staging are not yet implemented. \
                 Set DOCS_RS=1 or BAZEL_SKIP_CPP=1 only when skipping C++ compilation.",
                self.os, self.arch, self.env
            ));
        }
        Ok(())
    }

    #[cfg_attr(not(feature = "download-ortools"), allow(dead_code))]
    pub(crate) fn is_musl(&self) -> bool {
        self.os == "linux" && self.env == "musl"
    }
}

#[cfg_attr(not(feature = "download-ortools"), allow(dead_code))]
pub(crate) fn host_default_cache_dir() -> Option<PathBuf> {
    if cfg!(target_os = "macos") {
        crate::non_empty_env("HOME").map(|h| PathBuf::from(h).join("Library/Caches/cp_sat/ortools"))
    } else if cfg!(windows) {
        crate::non_empty_env("LOCALAPPDATA")
            .map(|d| PathBuf::from(d).join("cp_sat").join("ortools"))
    } else {
        crate::non_empty_env("XDG_CACHE_HOME")
            .map(|x| PathBuf::from(x).join("cp_sat/ortools"))
            .or_else(|| {
                crate::non_empty_env("HOME").map(|h| PathBuf::from(h).join(".cache/cp_sat/ortools"))
            })
    }
}

pub(crate) fn protoc_binary_name() -> String {
    format!("protoc{}", std::env::consts::EXE_SUFFIX)
}

pub(crate) fn can_run_target_protoc() -> bool {
    match (std::env::var("HOST"), std::env::var("TARGET")) {
        (Ok(host), Ok(target)) => host == target,
        _ => true,
    }
}
