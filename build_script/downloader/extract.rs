use std::fs::{self, File};
use std::io::BufReader;
use std::path::Path;

use flate2::read::MultiGzDecoder;
use tar::Archive;

use super::cache;
use super::catalog::ArchiveFormat;
use crate::BuildResult;

pub(crate) fn extract_archive(
    format: ArchiveFormat,
    archive_path: &Path,
    dest_dir: &Path,
) -> BuildResult<()> {
    match format {
        ArchiveFormat::TarGz => extract_tar_gz(archive_path, dest_dir),
    }
}

fn extract_tar_gz(archive_path: &Path, dest_dir: &Path) -> BuildResult<()> {
    let file = File::open(archive_path).map_err(|err| {
        format!(
            "Failed to open OR-Tools archive '{}': {err}",
            archive_path.display()
        )
    })?;
    let reader = BufReader::new(file);
    let decoder = MultiGzDecoder::new(reader);
    let mut archive = Archive::new(decoder);
    // Strip setuid/setgid/sticky bits while preserving executable bits (e.g. bin/protoc).
    archive.set_preserve_permissions(false);
    archive.unpack(dest_dir).map_err(|err| {
        format!(
            "Failed to extract OR-Tools archive '{}' into '{}': {err}",
            archive_path.display(),
            dest_dir.display()
        )
    })
}

pub(crate) fn detect_extracted_prefix(
    staging_dir: &Path,
    configured_strip_prefix: Option<&str>,
) -> BuildResult<String> {
    if let Some(rel) = configured_strip_prefix {
        let trimmed = rel.trim();
        if !cache::is_safe_relative_prefix(trimmed) {
            return Err(format!(
                "Invalid ORTOOLS_ARCHIVE_STRIP_PREFIX='{trimmed}': must be a relative path without '..' or root components."
            ));
        }
        let candidate = staging_dir.join(trimmed);
        if candidate.join("include").is_dir() && candidate.join("lib").is_dir() {
            return Ok(trimmed.to_string());
        }
    }

    if staging_dir.join("include").is_dir() && staging_dir.join("lib").is_dir() {
        return Ok(".".to_string());
    }

    if let Ok(entries) = fs::read_dir(staging_dir) {
        for entry in entries.flatten() {
            let path = entry.path();
            if path.is_dir() && path.join("include").is_dir() && path.join("lib").is_dir() {
                if let Some(name) = path.file_name().and_then(|n| n.to_str()) {
                    return Ok(name.to_string());
                }
            }
        }
    }

    Err(format!(
        "Extracted OR-Tools archive in '{}' did not contain expected 'include/' and 'lib/' directories.",
        staging_dir.display()
    ))
}
