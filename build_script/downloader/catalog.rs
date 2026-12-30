use crate::non_empty_env;
use crate::platform::TargetPlatform;
use crate::BuildResult;

const DEFAULT_ORTOOLS_VERSION: &str = "9.15";

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ArchiveFormat {
    TarGz,
}

impl ArchiveFormat {
    pub(crate) fn from_url(url: &str) -> BuildResult<Self> {
        let path = url.split(['?', '#']).next().unwrap_or(url);
        let lower = path.to_ascii_lowercase();
        if lower.ends_with(".tar.gz") || lower.ends_with(".tgz") {
            Ok(Self::TarGz)
        } else if lower.ends_with(".zip") {
            Err("Windows .zip archives are not yet supported by download-ortools".to_string())
        } else {
            Err(format!(
                "Unsupported OR-Tools archive format for URL '{url}'. Expected a .tar.gz or .tgz archive."
            ))
        }
    }

    pub(crate) fn temp_filename(self) -> &'static str {
        match self {
            Self::TarGz => "ortools.tar.gz",
        }
    }
}

pub(crate) fn validate_sha256_hex(raw: &str) -> BuildResult<String> {
    let trimmed = raw.trim();
    if trimmed.len() == 64 && trimmed.bytes().all(|b| b.is_ascii_hexdigit()) {
        Ok(trimmed.to_ascii_lowercase())
    } else {
        Err(format!(
            "Invalid SHA-256 digest '{trimmed}': expected exactly 64 hexadecimal characters."
        ))
    }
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
    let trimmed = raw.trim();
    let trimmed = trimmed.strip_prefix('v').unwrap_or(trimmed);
    match trimmed {
        "9.11.4210" => "9.11",
        "9.12.4544" => "9.12",
        "9.13.4784" => "9.13",
        "9.14.6206" => "9.14",
        "9.15.6755" => "9.15",
        other => other,
    }
}

pub(crate) struct ProtoDownloads {
    pub(crate) cp_model_url: String,
    pub(crate) cp_model_sha256: String,
    pub(crate) sat_parameters_url: String,
    pub(crate) sat_parameters_sha256: String,
}

pub(crate) struct ResolvedDownloadSpec {
    pub(crate) version_label: String,
    pub(crate) archive_url: String,
    pub(crate) archive_sha256: String,
    pub(crate) archive_format: ArchiveFormat,
    pub(crate) strip_prefix: Option<String>,
    pub(crate) proto_downloads: Option<ProtoDownloads>,
}

pub(crate) fn resolve_download_spec(target: &TargetPlatform) -> BuildResult<ResolvedDownloadSpec> {
    let raw_version =
        non_empty_env("ORTOOLS_VERSION").unwrap_or_else(|| DEFAULT_ORTOOLS_VERSION.to_string());
    let norm_version = normalize_version(&raw_version);

    let catalog_entry = CATALOG.iter().find(|entry| {
        entry.version == norm_version
            && entry.target_os == target.os
            && entry.target_arch == target.arch
    });

    let custom_url = non_empty_env("ORTOOLS_ARCHIVE_URL");
    let custom_sha256 = non_empty_env("ORTOOLS_ARCHIVE_SHA256");
    let custom_strip_prefix = non_empty_env("ORTOOLS_ARCHIVE_STRIP_PREFIX");

    if let Some(archive_url) = custom_url {
        let raw_sha256 = custom_sha256.ok_or_else(|| {
            "ORTOOLS_ARCHIVE_SHA256 must be provided when ORTOOLS_ARCHIVE_URL is set.".to_string()
        })?;
        let archive_sha256 = validate_sha256_hex(&raw_sha256)
            .map_err(|err| format!("Invalid ORTOOLS_ARCHIVE_SHA256: {err}"))?;
        let archive_format = ArchiveFormat::from_url(&archive_url)?;

        let proto_downloads = match catalog_entry {
            Some(entry) => Some(proto_downloads_from_entry(entry)?),
            None => {
                println!(
                    "cargo::warning=Custom ORTOOLS_ARCHIVE_URL does not match a cataloged release; \
                     falling back to workspace src/*.proto unless ORTOOLS_CP_MODEL_PROTO and \
                     ORTOOLS_SAT_PARAMETERS_PROTO are set."
                );
                None
            }
        };

        return Ok(ResolvedDownloadSpec {
            version_label: norm_version.to_string(),
            archive_url,
            archive_sha256,
            archive_format,
            strip_prefix: custom_strip_prefix
                .or_else(|| catalog_entry.map(|e| e.strip_prefix.to_string())),
            proto_downloads,
        });
    }

    if target.is_musl() {
        return Err(format!(
            "Target '{}-{}-{}' (musl) is not supported by `download-ortools`: \
             official OR-Tools release tarballs are linked against glibc. \
             Build or install a musl-compatible OR-Tools SDK and set ORTOOLS_PREFIX=/path/to/ortools \
             (or provide ORTOOLS_ARCHIVE_URL and ORTOOLS_ARCHIVE_SHA256).",
            target.arch, target.os, target.env
        ));
    }

    let entry = catalog_entry.ok_or_else(|| {
        format!(
            "No preconfigured OR-Tools release found for version='{raw_version}', \
             target_os='{}', target_arch='{}'. \
             Currently cataloged by `download-ortools`: macos/aarch64 (versions 9.11..=9.15). \
             Set ORTOOLS_PREFIX=/path/to/ortools or override ORTOOLS_ARCHIVE_URL + ORTOOLS_ARCHIVE_SHA256.",
            target.os, target.arch
        )
    })?;

    let archive_format = ArchiveFormat::from_url(entry.archive_url)?;
    let archive_sha256 = validate_sha256_hex(entry.archive_sha256)?;
    let proto_downloads = proto_downloads_from_entry(entry)?;

    Ok(ResolvedDownloadSpec {
        version_label: entry.version.to_string(),
        archive_url: entry.archive_url.to_string(),
        archive_sha256,
        archive_format,
        strip_prefix: Some(custom_strip_prefix.unwrap_or_else(|| entry.strip_prefix.to_string())),
        proto_downloads: Some(proto_downloads),
    })
}

fn proto_downloads_from_entry(entry: &ReleaseSpec) -> BuildResult<ProtoDownloads> {
    Ok(ProtoDownloads {
        cp_model_url: entry.cp_model_proto_url.to_string(),
        cp_model_sha256: validate_sha256_hex(entry.cp_model_proto_sha256)?,
        sat_parameters_url: entry.sat_parameters_proto_url.to_string(),
        sat_parameters_sha256: validate_sha256_hex(entry.sat_parameters_proto_sha256)?,
    })
}
