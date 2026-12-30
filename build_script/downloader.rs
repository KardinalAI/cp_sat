mod cache;
mod catalog;
mod extract;
mod transport;

use std::fs;
use std::io;
use std::path::{Path, PathBuf};

use crate::platform::TargetPlatform;
use crate::BuildResult;

pub(crate) struct DownloadedOrtools {
    pub prefix: PathBuf,
    pub cp_model_proto: PathBuf,
    pub sat_parameters_proto: PathBuf,
}

fn ensure_not_symlink(path: &Path) -> BuildResult<()> {
    match fs::symlink_metadata(path) {
        Ok(meta) if meta.file_type().is_symlink() => Err(format!(
            "Refusing to write to '{}' because extracted archive created a symlink there.",
            path.display()
        )),
        Ok(_) => Ok(()),
        Err(err) if err.kind() == io::ErrorKind::NotFound => Ok(()),
        Err(err) => Err(format!(
            "Failed to inspect staging path '{}': {err}",
            path.display()
        )),
    }
}

pub(crate) fn ensure_ortools(target: &TargetPlatform) -> BuildResult<DownloadedOrtools> {
    let spec = catalog::resolve_download_spec(target)?;
    let short_hash = &spec.archive_sha256[..12];

    let cache_root = cache::select_cache_root()?;
    let entry_name = format!(
        "v{}-{}-{}-{short_hash}",
        spec.version_label, target.os, target.arch
    );
    let entry_dir = cache_root.join(&entry_name);

    if let Some(existing) = cache::load_completed_entry(&entry_dir) {
        return Ok(existing);
    }

    let lock_path = cache_root.join(format!("{entry_name}.lock"));
    let _lock = cache::CacheLock::acquire(&lock_path)?;

    if let Some(existing) = cache::load_completed_entry(&entry_dir) {
        return Ok(existing);
    }

    let staging = tempfile::Builder::new()
        .prefix(&format!(".{entry_name}.staging-"))
        .tempdir_in(&cache_root)
        .map_err(|err| {
            format!(
                "Failed to create staging directory in '{}': {err}",
                cache_root.display()
            )
        })?;

    let agent = transport::build_agent();
    let archive_file = staging.path().join(spec.archive_format.temp_filename());
    transport::download_and_verify(
        &agent,
        &spec.archive_url,
        &spec.archive_sha256,
        &archive_file,
    )?;
    extract::extract_archive(spec.archive_format, &archive_file, staging.path())?;
    let _ = fs::remove_file(&archive_file);

    let rel_prefix =
        extract::detect_extracted_prefix(staging.path(), spec.strip_prefix.as_deref())?;

    if let Some(protos) = &spec.proto_downloads {
        let protos_dir = staging.path().join("protos");
        ensure_not_symlink(&protos_dir)?;
        fs::create_dir_all(&protos_dir).map_err(|err| {
            format!(
                "Failed to create staging protos directory '{}': {err}",
                protos_dir.display()
            )
        })?;
        let cp_model_dest = protos_dir.join("cp_model.proto");
        let sat_parameters_dest = protos_dir.join("sat_parameters.proto");
        ensure_not_symlink(&cp_model_dest)?;
        ensure_not_symlink(&sat_parameters_dest)?;
        transport::download_and_verify(
            &agent,
            &protos.cp_model_url,
            &protos.cp_model_sha256,
            &cp_model_dest,
        )?;
        transport::download_and_verify(
            &agent,
            &protos.sat_parameters_url,
            &protos.sat_parameters_sha256,
            &sat_parameters_dest,
        )?;
    }

    let marker_path = staging.path().join(cache::COMPLETE_MARKER);
    ensure_not_symlink(&marker_path)?;
    fs::write(&marker_path, format!("{rel_prefix}\n")).map_err(|err| {
        format!(
            "Failed to write OR-Tools cache completion marker in '{}': {err}",
            staging.path().display()
        )
    })?;

    match fs::symlink_metadata(&entry_dir) {
        Ok(meta) if meta.file_type().is_dir() => {
            fs::remove_dir_all(&entry_dir).map_err(|err| {
                format!(
                    "Failed to remove stale OR-Tools cache directory '{}': {err}",
                    entry_dir.display()
                )
            })?;
        }
        Ok(_) => {
            fs::remove_file(&entry_dir).map_err(|err| {
                format!(
                    "Failed to remove stale OR-Tools cache path '{}': {err}",
                    entry_dir.display()
                )
            })?;
        }
        Err(err) if err.kind() == io::ErrorKind::NotFound => {}
        Err(err) => {
            return Err(format!(
                "Failed to inspect OR-Tools cache path '{}': {err}",
                entry_dir.display()
            ));
        }
    }

    fs::rename(staging.path(), &entry_dir).map_err(|err| {
        format!(
            "Failed to finalize OR-Tools cache directory '{}' -> '{}': {err}",
            staging.path().display(),
            entry_dir.display()
        )
    })?;
    let _ = staging.keep();

    cache::load_completed_entry(&entry_dir).ok_or_else(|| {
        format!(
            "Newly extracted OR-Tools cache entry '{}' failed validation.",
            entry_dir.display()
        )
    })
}
