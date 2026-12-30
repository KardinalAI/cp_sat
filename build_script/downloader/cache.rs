use std::fs::{self, File, OpenOptions, TryLockError};
use std::path::{Component, Path, PathBuf};

use super::DownloadedOrtools;
use crate::non_empty_env;
use crate::platform;
use crate::BuildResult;

pub(crate) const COMPLETE_MARKER: &str = ".complete";

fn is_writable_cache_dir(dir: &Path) -> bool {
    fs::create_dir_all(dir).is_ok() && tempfile::NamedTempFile::new_in(dir).is_ok()
}

pub(crate) fn select_cache_root() -> BuildResult<PathBuf> {
    if let Some(explicit) = non_empty_env("ORTOOLS_CACHE_DIR") {
        let dir = PathBuf::from(explicit);
        fs::create_dir_all(&dir).map_err(|err| {
            format!(
                "Failed to create ORTOOLS_CACHE_DIR='{}': {err}",
                dir.display()
            )
        })?;
        return Ok(dir);
    }

    if let Some(dir) = platform::host_default_cache_dir() {
        if is_writable_cache_dir(&dir) {
            return Ok(dir);
        }
    }

    let out_dir = std::env::var("OUT_DIR").map_err(|err| format!("OUT_DIR must be set: {err}"))?;
    let fallback = PathBuf::from(out_dir).join("ortools-cache");
    fs::create_dir_all(&fallback).map_err(|err| {
        format!(
            "Failed to create fallback OR-Tools cache directory '{}': {err}",
            fallback.display()
        )
    })?;
    Ok(fallback)
}

/// Advisory OS file lock guarding a single OR-Tools cache entry.
///
/// The lock file is intentionally NOT unlinked on drop: unlinking an `flock`-ed
/// file on Unix allows a concurrent process to create and lock a new inode
/// while the previous holder is still running.
pub(crate) struct CacheLock {
    _file: File,
}

impl CacheLock {
    pub(crate) fn acquire(lock_path: &Path) -> BuildResult<Self> {
        let file = OpenOptions::new()
            .read(true)
            .write(true)
            .create(true)
            .truncate(false)
            .open(lock_path)
            .map_err(|err| {
                format!(
                    "Failed to open OR-Tools cache lock '{}': {err}",
                    lock_path.display()
                )
            })?;

        match file.try_lock() {
            Ok(()) => Ok(Self { _file: file }),
            Err(TryLockError::WouldBlock) => {
                file.lock().map_err(|err| {
                    format!(
                        "Failed to acquire OR-Tools cache lock '{}': {err}",
                        lock_path.display()
                    )
                })?;
                Ok(Self { _file: file })
            }
            Err(TryLockError::Error(err)) => Err(format!(
                "Failed to acquire OR-Tools cache lock '{}': {err}",
                lock_path.display()
            )),
        }
    }
}

pub(crate) fn is_safe_relative_prefix(rel: &str) -> bool {
    let trimmed = rel.trim();
    !trimmed.is_empty()
        && Path::new(trimmed)
            .components()
            .all(|c| matches!(c, Component::CurDir | Component::Normal(_)))
}

pub(crate) fn load_completed_entry(entry_dir: &Path) -> Option<DownloadedOrtools> {
    let marker_path = entry_dir.join(COMPLETE_MARKER);
    let raw_rel_prefix = fs::read_to_string(marker_path).ok()?;
    let rel_prefix = raw_rel_prefix.trim();
    if !is_safe_relative_prefix(rel_prefix) {
        return None;
    }

    let prefix = entry_dir.join(rel_prefix);
    if !prefix.join("include").is_dir() || !prefix.join("lib").is_dir() {
        return None;
    }

    let cp_proto = entry_dir.join("protos/cp_model.proto");
    let sp_proto = entry_dir.join("protos/sat_parameters.proto");
    let (cp_model_proto, sat_parameters_proto) = if cp_proto.is_file() && sp_proto.is_file() {
        (cp_proto, sp_proto)
    } else {
        println!(
            "cargo::warning=Cached OR-Tools entry '{}' is missing protos/; \
             falling back to workspace src/*.proto.",
            entry_dir.display()
        );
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
