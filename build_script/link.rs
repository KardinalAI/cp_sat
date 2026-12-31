use std::fs;
use std::path::Path;

use crate::BuildResult;

const DEFAULT_COMPILE_DEFINITIONS: &[(&str, Option<&str>)] = &[
    ("OR_PROTO_DLL", Some("")),
    ("USE_BOP", None),
    ("USE_CBC", None),
    ("USE_CLP", None),
    ("USE_GLOP", None),
    ("USE_HIGHS", None),
    ("USE_MATH_OPT", None),
    ("USE_PDLP", None),
    ("USE_SCIP", None),
];

const ABSEIL_LIBS: &[&str] = &[
    "absl_raw_hash_set",
    "absl_raw_logging_internal",
    "absl_time",
    "absl_hash",
    "absl_log_internal_message",
    "absl_log_internal_check_op",
    "absl_flags_internal",
    "absl_flags_reflection",
    "absl_strings",
    "absl_status",
    "absl_statusor",
    "absl_synchronization",
];

fn parse_cmake_compile_definitions(ortools_prefix: &Path) -> Option<Vec<(String, Option<String>)>> {
    let cmake_path = ortools_prefix.join("lib/cmake/ortools/ortoolsTargets.cmake");
    let contents = fs::read_to_string(cmake_path).ok()?;

    let mut in_ortools_props = false;
    let mut raw_defs = None;
    for line in contents.lines() {
        let trimmed = line.trim();
        if trimmed.starts_with("set_target_properties(ortools::ortools PROPERTIES") {
            in_ortools_props = true;
            continue;
        }
        if !in_ortools_props {
            continue;
        }
        if trimmed == ")" {
            break;
        }
        if let Some(rest) = trimmed.strip_prefix("INTERFACE_COMPILE_DEFINITIONS") {
            let Some(quoted) = rest.trim_start().strip_prefix('"') else {
                continue;
            };
            if let Some((value, _)) = quoted.split_once('"') {
                raw_defs = Some(value);
                break;
            }
        }
    }

    let mut defs = Vec::new();
    for entry in raw_defs?.split(';') {
        let entry = entry.trim();
        if entry.is_empty() || entry.contains("$<") {
            continue;
        }
        if let Some((key, value)) = entry.split_once('=') {
            let key = key.trim();
            if !key.is_empty() {
                defs.push((key.to_string(), Some(value.to_string())));
            }
        } else {
            defs.push((entry.to_string(), None));
        }
    }

    if defs.is_empty() {
        None
    } else {
        Some(defs)
    }
}

fn is_debug_ortools_sdk(ortools_prefix: &Path) -> bool {
    let cmake_dir = ortools_prefix.join("lib/cmake/ortools");
    cmake_dir.join("ortoolsTargets-debug.cmake").is_file()
        && !cmake_dir.join("ortoolsTargets-release.cmake").is_file()
        && !cmake_dir
            .join("ortoolsTargets-relwithdebinfo.cmake")
            .is_file()
        && !cmake_dir.join("ortoolsTargets-minsizerel.cmake").is_file()
}

pub(crate) fn compile_cpp_and_link(ortools_prefix: &Path) -> BuildResult<()> {
    let ortools_include_dir = ortools_prefix.join("include");
    let ortools_lib_dir = ortools_prefix.join("lib");

    let mut build = cxx_build::bridge("src/ffi.rs");
    build.cpp(true).std("c++20");

    let mut defines_ndebug = false;
    if let Some(defs) = parse_cmake_compile_definitions(ortools_prefix) {
        for (key, value) in &defs {
            if key == "NDEBUG" {
                defines_ndebug = true;
            }
            build.define(key, value.as_deref());
        }
    } else {
        for &(key, value) in DEFAULT_COMPILE_DEFINITIONS {
            build.define(key, value);
        }
    }

    // `ortools/util/time_limit.h` conditionally adds `deterministic_counters_`
    // under `#ifndef NDEBUG`. Prebuilt OR-Tools Release archives are compiled
    // with `-DNDEBUG`, whereas `cc-rs` omits it even in Cargo `--release`
    // builds; omitting `-DNDEBUG` causes `~TimeLimit()` to destroy an
    // uninitialized `absl::flat_hash_map` (SIGSEGV).
    if !defines_ndebug && !is_debug_ortools_sdk(ortools_prefix) {
        build.define("NDEBUG", None);
    }

    build.file("src/cp-sat-wrapper.cc");

    let is_msvc = build.get_compiler().is_like_msvc();
    if is_msvc {
        build
            .flag("/DNOMINMAX")
            .flag("/EHsc")
            .flag("/utf-8")
            .include(&ortools_include_dir);
    } else {
        build.flag("-isystem").flag(&ortools_include_dir);
    }

    build
        .try_compile("cp_sat_wrapper")
        .map_err(|err| format!("Failed to compile C++ wrapper: {err}"))?;

    // GNU `ld` resolves libraries left-to-right, so emit `ortools` before
    // `protobuf` and `absl_*`.
    println!(
        "cargo::rustc-link-search=native={}",
        ortools_lib_dir.display()
    );
    println!("cargo::rustc-link-lib=dylib=ortools");

    // OR-Tools <= 9.11 bundles static libprotobuf.a; 9.12+ ships separated dylibs.
    if ortools_lib_dir.join("libprotobuf.a").exists() {
        println!("cargo::rustc-link-lib=static=protobuf");
    } else {
        println!("cargo::rustc-link-lib=dylib=protobuf");
        for absl_lib in ABSEIL_LIBS {
            if ortools_lib_dir
                .join(format!("lib{absl_lib}.dylib"))
                .exists()
                || ortools_lib_dir.join(format!("lib{absl_lib}.so")).exists()
            {
                println!("cargo::rustc-link-lib=dylib={absl_lib}");
            }
        }
    }

    if !is_msvc {
        println!(
            "cargo::rustc-link-arg=-Wl,-rpath,{}",
            ortools_lib_dir.display()
        );
    }

    Ok(())
}
