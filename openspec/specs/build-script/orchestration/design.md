# build-script/orchestration Design

## Context

This document explains how [spec.md](spec.md) is implemented across `build_script/main.rs`, `build_script/platform.rs`, and `build_script/sdk.rs`, wired into Cargo via `build = "build_script/main.rs"` in `Cargo.toml` and into Bazel via `//:proto_build_script` in `BUILD` (with `BAZEL_SKIP_CPP=1`, explicit `ORTOOLS_*_PROTO` paths, and `PROTOC`).

The crate targets Rust edition 2021 (MSRV `1.101.0`, pinned in `rust-toolchain.toml`) and Bazel `9.4.0` (`rules_rust 0.76.1`). See [spec.md](spec.md) for the normative behavioral contract.

## Goals / Non-Goals

**Goals:**
- Keep build-script orchestration modular, small, and easy to audit without monolithic single-file growth.
- Emit exclusively modern `cargo::` double-colon directives with clean, non-panicking failure diagnostics.
- Maintain strict separation between build-host identity (cache directory, `protoc` execution) and target identity (`CARGO_CFG_TARGET_*`).
- Support Cargo default builds, `--features download-ortools`, offline `docs.rs` builds, and hermetic Bazel `//:proto_build_script` runs through one entry point.

**Non-Goals:**
- Windows MSVC C++ compilation, linking, or runtime DLL staging (deferred; fails fast in `platform.rs`).
- Replacing `protoc` with pure-Rust `protox` (deferred because `protox 0.10` targets `prost 0.14`, while `cp_sat` pins `prost 0.13.5`).

## Decisions

### 1. `build_script/` directory layout instead of `build/`
- **Choice:** Set `build = "build_script/main.rs"` in `Cargo.toml`, `srcs = glob(["build_script/**/*.rs"])` + `crate_root = "build_script/main.rs"` in `BUILD`, and use sibling module files (`downloader.rs` + `downloader/*.rs`) without `mod.rs`.
- **Rationale:** On case-insensitive filesystems (macOS APFS, Windows NTFS), a `build/` directory collides directly with Bazel's root `BUILD` file. `build_script/` also avoids confusion with C/CMake `build/` output directories. Setting `crate_root` explicitly is required by `rules_rust 0.76.1` whenever `cargo_build_script` has more than one source file.
- **Alternatives considered:**
  - `build/main.rs` with `BUILD` renamed to `BUILD.bazel`: rejected to avoid disrupting existing Bazel conventions and references.
  - Monolithic root `build.rs` (828 lines): rejected due to poor readability and mixed concerns.

### 2. Structured `BuildResult<T>` + `ExitCode` instead of `panic!` or `process::exit`
- **Choice:** Define `type BuildResult<T> = Result<T, String>;` and `fn main() -> ExitCode`. On `Err(err)`, emit each line via `println!("cargo::error={line}")` to stdout and return `ExitCode::FAILURE`.
- **Rationale:** Eliminates backtrace noise on expected user/environment errors, avoids duplicate stderr lines under `rules_rust 0.76.1`'s `cargo_build_script_runner` (which prints both stdout and stderr on non-zero exit), and guarantees `Drop` destructors (such as `tempfile::TempDir` staging cleanup) run on error — unlike `std::process::exit(1)`.
- **Alternatives considered:**
  - Scattered `panic!`/`expect` calls: rejected for noisy backtraces and inconsistent error handling.
  - `cargo::error=` plus `eprintln!`: rejected because Bazel prints both streams on failure, duplicating every message.

### 3. Upfront `rerun-if-*` registration with selective watches
- **Choice:** Call `emit_rerun_directives(skip_cpp)` immediately after computing `skip_cpp` and before platform checks or SDK resolution. Watch `src/ffi.rs`, `src/cp-sat-wrapper.h`, and `src/cp-sat-wrapper.cc` only when `!skip_cpp`. Gate downloader/cache env watches behind `#[cfg(feature = "download-ortools")]`, and intentionally omit proxy env vars (`HTTP_PROXY`, `HTTPS_PROXY`, `ALL_PROXY`, `NO_PROXY`, and lowercase variants).
- **Rationale:** Registering watches upfront ensures Cargo remembers invalidation triggers even after a failing build. Omitting C++ watches in skip-C++ mode avoids spurious `docs.rs`/Bazel rebuilds, and excluding proxy variables prevents changing corporate/local network environments from invalidating already-cached C++ artifacts.

### 4. Trimmed `non_empty_env` and explicit `env_is_truthy` parsing
- **Choice:** Trim user-configurable environment variables and treat empty/whitespace-only strings as `None`. Parse `DOCS_RS` and `BAZEL_SKIP_CPP` with `env_is_truthy`, treating absent, `""`, `"0"`, `"false"`, `"no"`, and `"off"` (ASCII case-insensitive) as `false`.
- **Rationale:** Previously `.is_some()` caused `DOCS_RS=0`, `DOCS_RS=false`, or `BAZEL_SKIP_CPP=""` to silently skip C++ compilation and fail later at link time. Trimming avoids silent lookup failures on whitespace-padded paths or digests.

### 5. Explicit target vs. host platform separation
- **Choice:** Capture `TargetPlatform { os, arch, env }` from `CARGO_CFG_TARGET_OS`, `CARGO_CFG_TARGET_ARCH`, and `CARGO_CFG_TARGET_ENV` for compatibility guards and catalog lookups. Use compile-time `cfg!()` and `std::env::consts::EXE_SUFFIX` for build-host cache directory selection and `protoc` filename lookup, guarded by `HOST == TARGET` (`can_run_target_protoc()`).
- **Rationale:** Inside a Cargo build script, `cfg!()` reflects the *host* machine, not the compilation target. Mixing the two picks the wrong cache path during cross-compilation or tries to execute a target-architecture `protoc` binary on the host.

### 6. Strict `ORTOOLS_*_PROTO` pair validation and include deduplication
- **Choice:** Fail fast if only one of `ORTOOLS_CP_MODEL_PROTO` or `ORTOOLS_SAT_PARAMETERS_PROTO` is set. Normalize empty `Path::parent()` (bare filenames like `"cp_model.proto"`) to `"."`, reject paths without a parent (e.g., `"/"`), and deduplicate both parent directories in order before passing them to `prost_build`.
- **Rationale:** Prevents silent half-override drift (mixing one custom `.proto` with one workspace `.proto`) and fixes bare-filename include paths while supporting overrides whose two `.proto` files live in separate directories.

## Risks / Trade-offs

- **Missing `protos/` fallback suppresses `rerun-if-changed` on `src/*.proto`** → In the current implementation, `build_script/downloader/cache.rs` returns workspace `src/*.proto` inside `DownloadedOrtools`, which `sdk.rs` maps to `downloaded_protos: Some(...)` so `main.rs` sets `watch_protos = false` (and emits a duplicate warning on uncataloged custom URLs). Tracked as a follow-up hardening change to return `Option<(PathBuf, PathBuf)>` for cached protos.
- **Cargo-owned env vars read without trimming or non-UTF-8 support** → `CARGO_CFG_TARGET_*`, `HOST`, `TARGET`, and `OUT_DIR` use raw `std::env::var`, which matches Cargo's contract. Non-UTF-8 paths in `non_empty_env` are treated as unset; revisit with `OsString` only if non-UTF-8 paths become a real requirement.
- **Windows guard blocks `windows-gnu` as well as `windows-msvc`** → Intentional fail-fast until full Windows linking, import libraries, and runtime DLL staging are designed and verified in CI.
