mod link;
mod platform;
mod sdk;

#[cfg(feature = "download-ortools")]
mod downloader;

use std::path::{Path, PathBuf};
use std::process::ExitCode;

pub(crate) type BuildResult<T> = Result<T, String>;

pub(crate) fn non_empty_env(key: &str) -> Option<String> {
    let value = std::env::var(key).ok()?;
    let trimmed = value.trim();
    if trimmed.is_empty() {
        None
    } else {
        Some(trimmed.to_string())
    }
}

pub(crate) fn env_is_truthy(key: &str) -> bool {
    let Some(value) = non_empty_env(key) else {
        return false;
    };
    !matches!(
        value.to_ascii_lowercase().as_str(),
        "0" | "false" | "no" | "off"
    )
}

fn normalize_parent(path: &Path, label: &str) -> BuildResult<PathBuf> {
    let parent = path.parent().ok_or_else(|| {
        format!(
            "{label} ('{}') must have a parent directory",
            path.display()
        )
    })?;
    if parent.as_os_str().is_empty() {
        Ok(PathBuf::from("."))
    } else {
        Ok(parent.to_path_buf())
    }
}

fn unique_include_dirs(
    cp_path: &Path,
    sp_path: &Path,
    cp_label: &str,
    sp_label: &str,
) -> BuildResult<Vec<PathBuf>> {
    let cp_dir = normalize_parent(cp_path, cp_label)?;
    let sp_dir = normalize_parent(sp_path, sp_label)?;
    let mut dirs = vec![cp_dir];
    if sp_dir != dirs[0] {
        dirs.push(sp_dir);
    }
    Ok(dirs)
}

fn resolve_proto_paths(
    sdk: Option<&sdk::ResolvedSdk>,
) -> BuildResult<(PathBuf, PathBuf, Vec<PathBuf>, bool)> {
    match (
        non_empty_env("ORTOOLS_CP_MODEL_PROTO"),
        non_empty_env("ORTOOLS_SAT_PARAMETERS_PROTO"),
    ) {
        (Some(cp), Some(sp)) => {
            let cp_path = PathBuf::from(cp);
            let sp_path = PathBuf::from(sp);
            let include_dirs = unique_include_dirs(
                &cp_path,
                &sp_path,
                "ORTOOLS_CP_MODEL_PROTO",
                "ORTOOLS_SAT_PARAMETERS_PROTO",
            )?;
            return Ok((cp_path, sp_path, include_dirs, true));
        }
        (Some(_), None) | (None, Some(_)) => {
            return Err(
                "Both ORTOOLS_CP_MODEL_PROTO and ORTOOLS_SAT_PARAMETERS_PROTO must be set \
                 together (only one is currently set)."
                    .to_string(),
            );
        }
        (None, None) => {}
    }

    if let Some((cp_path, sp_path)) = sdk.and_then(|s| s.downloaded_protos.as_ref()) {
        let include_dirs = unique_include_dirs(
            cp_path,
            sp_path,
            "downloaded cp_model.proto",
            "downloaded sat_parameters.proto",
        )?;
        return Ok((cp_path.clone(), sp_path.clone(), include_dirs, false));
    }

    Ok((
        PathBuf::from("src/cp_model.proto"),
        PathBuf::from("src/sat_parameters.proto"),
        vec![PathBuf::from("src")],
        true,
    ))
}

fn emit_rerun_directives(skip_cpp: bool) {
    if !skip_cpp {
        println!("cargo::rerun-if-changed=src/ffi.rs");
        println!("cargo::rerun-if-changed=src/cp-sat-wrapper.h");
        println!("cargo::rerun-if-changed=src/cp-sat-wrapper.cc");
    }
    for env_key in [
        "BAZEL_SKIP_CPP",
        "DOCS_RS",
        "ORTOOLS_CP_MODEL_PROTO",
        "ORTOOLS_PREFIX",
        "ORTOOLS_SAT_PARAMETERS_PROTO",
        "PROTOC",
    ] {
        println!("cargo::rerun-if-env-changed={env_key}");
    }
    #[cfg(feature = "download-ortools")]
    for env_key in [
        "HOME",
        "LOCALAPPDATA",
        "ORTOOLS_ARCHIVE_SHA256",
        "ORTOOLS_ARCHIVE_STRIP_PREFIX",
        "ORTOOLS_ARCHIVE_URL",
        "ORTOOLS_CACHE_DIR",
        "ORTOOLS_VERSION",
        "XDG_CACHE_HOME",
    ] {
        println!("cargo::rerun-if-env-changed={env_key}");
    }
}

fn run() -> BuildResult<()> {
    let skip_cpp = env_is_truthy("DOCS_RS") || env_is_truthy("BAZEL_SKIP_CPP");
    emit_rerun_directives(skip_cpp);

    let target = platform::TargetPlatform::from_cargo_env();
    if !skip_cpp {
        target.ensure_cpp_supported()?;
    }

    let sdk = sdk::resolve_ortools_sdk(skip_cpp, &target)?;
    let (cp_model_proto, sat_parameters_proto, include_dirs, watch_protos) =
        resolve_proto_paths(sdk.as_ref())?;

    if watch_protos {
        println!("cargo::rerun-if-changed={}", cp_model_proto.display());
        println!("cargo::rerun-if-changed={}", sat_parameters_proto.display());
    }

    let mut prost_cfg = prost_build::Config::new();
    if non_empty_env("PROTOC").is_none() && platform::can_run_target_protoc() {
        if let Some(sdk_ref) = sdk.as_ref() {
            let bundled_protoc = sdk_ref
                .prefix
                .join("bin")
                .join(platform::protoc_binary_name());
            if bundled_protoc.is_file() {
                prost_cfg.protoc_executable(bundled_protoc);
            }
        }
    }

    prost_cfg
        .compile_protos(&[&cp_model_proto, &sat_parameters_proto], &include_dirs)
        .map_err(|err| format!("Failed to compile CP-SAT .proto definitions: {err}"))?;

    if let Some(sdk_ref) = sdk.as_ref() {
        link::compile_cpp_and_link(&sdk_ref.prefix)?;
    }

    Ok(())
}

fn main() -> ExitCode {
    if let Err(err) = run() {
        for line in err.lines() {
            println!("cargo::error={line}");
        }
        return ExitCode::FAILURE;
    }
    ExitCode::SUCCESS
}
