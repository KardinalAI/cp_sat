use std::path::PathBuf;

use crate::platform::TargetPlatform;
use crate::{non_empty_env, BuildResult};

pub(crate) struct ResolvedSdk {
    pub prefix: PathBuf,
    pub downloaded_protos: Option<(PathBuf, PathBuf)>,
}

pub(crate) fn resolve_ortools_sdk(
    skip_cpp: bool,
    target: &TargetPlatform,
) -> BuildResult<Option<ResolvedSdk>> {
    if skip_cpp {
        return Ok(None);
    }

    if let Some(prefix_str) = non_empty_env("ORTOOLS_PREFIX") {
        let prefix = PathBuf::from(&prefix_str);
        if !prefix.join("include").is_dir() || !prefix.join("lib").is_dir() {
            return Err(format!(
                "ORTOOLS_PREFIX='{}' does not contain expected 'include/' and 'lib/' directories.",
                prefix.display()
            ));
        }
        return Ok(Some(ResolvedSdk {
            prefix,
            downloaded_protos: None,
        }));
    }

    #[cfg(feature = "download-ortools")]
    {
        let downloaded = crate::downloader::ensure_ortools(target)?;
        Ok(Some(ResolvedSdk {
            prefix: downloaded.prefix,
            downloaded_protos: Some((downloaded.cp_model_proto, downloaded.sat_parameters_proto)),
        }))
    }

    #[cfg(not(feature = "download-ortools"))]
    {
        let _ = target;
        let default_prefix = PathBuf::from("/opt/ortools");
        if !default_prefix.join("include").is_dir() {
            println!(
                "cargo::warning=ORTOOLS_PREFIX is not set and /opt/ortools/include was not found. \
                 If compilation fails, set ORTOOLS_PREFIX=/path/to/ortools or build with \
                 `--features download-ortools`."
            );
        }
        Ok(Some(ResolvedSdk {
            prefix: default_prefix,
            downloaded_protos: None,
        }))
    }
}
