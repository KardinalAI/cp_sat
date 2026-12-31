# build-script/ortools-linking Design

## Context

This document explains how [spec.md](spec.md) is implemented in `build_script/link.rs`, compiling `src/ffi.rs` (`#[cxx::bridge]`) and `src/cp-sat-wrapper.cc` against a resolved OR-Tools SDK and emitting native linker directives.

In Cargo builds, `build_script/link.rs` runs only when `build-script/orchestration` leaves skip-C++ mode inactive and passes the target C++ platform support guard. In Bazel builds, `BAZEL_SKIP_CPP=1` skips `link.rs`; `cp_sat_wrapper_cc` and `ext/ortools.BUILD` handle C++ compilation and `CcInfo` linking instead, while `cp_sat_doc_test` in `BUILD` supplies explicit rustdoc link flags. See [spec.md](spec.md) for the normative behavioral contract.

## Goals / Non-Goals

**Goals:**
- Compile the C++20 `cxx` FFI bridge cleanly across both OR-Tools `<= 9.11` (bundled static `libprotobuf.a`) and `9.12+` (separated shared protobuf and Abseil libraries).
- Adapt preprocessor definitions dynamically to the target SDK's CMake export metadata, with a safe fallback for SDKs lacking CMake files.
- Ensure GNU `ld`-compatible link ordering and suppress noisy third-party header warnings.

**Non-Goals:**
- Active Windows MSVC `.lib`/`.dll` linking or runtime DLL staging (the `is_msvc` branch in `link.rs` is dormant behind `platform.rs`'s fail-fast guard until Windows CI is onboarded).
- Propagating runtime rpath automatically to downstream Cargo consumer binaries (Cargo does not forward `rustc-link-arg` across crate boundaries).

## Decisions

### 1. Scoped `ortoolsTargets.cmake` parser with hardcoded fallback
- **Choice:** Parse `INTERFACE_COMPILE_DEFINITIONS` from `set_target_properties(ortools::ortools PROPERTIES ...)` in `<prefix>/lib/cmake/ortools/ortoolsTargets.cmake`, splitting on `;`, skipping empty entries, empty keys (`=val`), and tokens containing `$<` (CMake generator expressions). Pass `KEY=` as empty value (`-DKEY=`), `KEY=VAL` as unquoted value (`-DKEY=VAL`), and bare `KEY` as flag (`-DKEY`). Fall back to `DEFAULT_COMPILE_DEFINITIONS` (`OR_PROTO_DLL=""` plus the 8 `USE_*` solver defines, matching `ext/ortools.BUILD`) when the file or property is absent or yields zero definitions.
- **Rationale:** Official OR-Tools archives ship a relocatable `ortoolsTargets.cmake` (`${_IMPORT_PREFIX}`), so reading it directly stays accurate across OR-Tools versions and custom/minimal SDK builds lacking certain solvers.
- **Alternatives considered:**
  - `pkg-config`: rejected because official OR-Tools archives do not ship `ortools.pc`, and their `protobuf.pc` embeds non-relocatable absolute builder paths.
  - Hardcoded defines only: rejected because minimal custom OR-Tools builds may omit solvers or require different `OR_PROTO_DLL` settings (e.g., future Windows DLL builds).

### 2. GNU `ld`-safe link order (`ortools` -> `protobuf` -> `absl_*`)
- **Choice:** Emit `cargo::rustc-link-search=native=<prefix>/lib`, then `cargo::rustc-link-lib=dylib=ortools`, then `protobuf`, then any probed Abseil dylibs.
- **Rationale:** Linux GNU `ld` resolves libraries strictly left-to-right in a single pass; symbols needed by `libortools` must appear *after* `ortools`. macOS `ld64` masks reversed order, which previously hid the bug for static `libprotobuf.a` builds.

### 3. `libprotobuf.a` layout switch + curated 12-library Abseil superset
- **Choice:** Detect OR-Tools `<= 9.11` vs `9.12+` by checking `<prefix>/lib/libprotobuf.a`. When present, emit `static=protobuf` and no Abseil dylibs. Otherwise emit `dylib=protobuf` and probe `<prefix>/lib` for each name in `ABSEIL_LIBS` (`absl_raw_hash_set`, `absl_raw_logging_internal`, `absl_time`, `absl_hash`, `absl_log_internal_message`, `absl_log_internal_check_op`, `absl_flags_internal`, `absl_flags_reflection`, `absl_strings`, `absl_status`, `absl_statusor`, `absl_synchronization`), emitting only those present as `lib<lib>.dylib` or `lib<lib>.so`.
- **Rationale:** `nm -u` inspection of compiled `cp-sat-wrapper.o` objects showed `v9.15` directly referencing 2 Abseil libraries while an older `absl::lts_20240722` build directly referenced 7 — depending on inlining and optimization level. An existence-filtered 12-library superset handles version/flag shifts without linking all ~60+ Abseil dylibs.
- **Alternatives considered:**
  - Hardcoding only 2 Abseil libs (`absl_raw_hash_set`, `absl_raw_logging_internal`): rejected as fragile across compiler flags and OR-Tools versions.
  - Linking every `libabsl_*.dylib`/`.so` in `lib/`: rejected for unnecessary `LC_LOAD_DYLIB` / `DT_NEEDED` bloat.

### 4. `-isystem` header inclusion and release `NDEBUG` ABI parity
- **Choice:** Pass `-isystem <prefix>/include` on Clang/GCC instead of `-I`, and define `NDEBUG` unless already provided by CMake `INTERFACE_COMPILE_DEFINITIONS` or targeting a debug-only CMake SDK (`is_debug_ortools_sdk()` checks for `ortoolsTargets-debug.cmake` without `release`/`relwithdebinfo`/`minsizerel` target files). In Bazel, `ext/ortools.BUILD` adds `"NDEBUG"` to `defines` on `@ortools-lib//:ortools`.
- **Rationale:** `-isystem` suppresses warnings originating inside third-party OR-Tools, Protobuf, and Abseil headers so downstream builds with `-D warnings` remain clean. Prebuilt OR-Tools Release archives are compiled with `-DNDEBUG`, whereas neither `cc-rs`/`cxx-build` (even in Cargo `--release`) nor Bazel `fastbuild` defines it by default. Because `ortools/util/time_limit.h` conditionally adds `absl::flat_hash_map<std::string, double> deterministic_counters_` under `#ifndef NDEBUG`, omitting `-DNDEBUG` creates a `TimeLimit` layout mismatch that destroys uninitialized memory in `~TimeLimit()` (`SIGSEGV` on Linux `glibc` and under macOS `MallocScribble=1`).

### 5. Non-MSVC `-Wl,-rpath` emission and Bazel divergence
- **Choice:** Emit `cargo::rustc-link-arg=-Wl,-rpath,<prefix>/lib` when `!is_msvc` so this crate's own Cargo binaries and tests run without setting `LD_LIBRARY_PATH`/`DYLD_LIBRARY_PATH`. In Bazel, regular targets rely on `CcInfo` with `LC_ID_DYLIB` soname hardlinks staged by `extensions.bzl` and `ext/ortools.BUILD`, while `cp_sat_doc_test` in `BUILD` passes explicit `-Lnative`, `-lortools`/`-lprotobuf`/`-labsl_*`, and `-Wl,-rpath` flags because `rules_rust`'s `rust_doc_test` omits `CcInfo` dynamic-library flags.

## Risks / Trade-offs

- **CMake parser is intentionally minimal** → Assumes a multi-line `set_target_properties(ortools::ortools PROPERTIES ...)` block with closing `)` on its own line and a single-line double-quoted `INTERFACE_COMPILE_DEFINITIONS` value without escaped quotes. Any format deviation falls back cleanly to `DEFAULT_COMPILE_DEFINITIONS`.
- **Fallback defines drift vs. `ext/ortools.BUILD`** → Both lists currently carry the same 9 macros; keep them aligned when updating OR-Tools compile definitions (tracked in `openspec/config.yaml`).
- **Cargo `rustc-link-arg` rpath does not propagate to downstream crates** → Downstream consumers must supply `LD_LIBRARY_PATH` (Linux), `DYLD_LIBRARY_PATH` (macOS), or their own `-Wl,-rpath`.
- **Linux `DT_RUNPATH` and `lib64/` installs** → Official OR-Tools archives embed `$ORIGIN` `INSTALL_RPATH` and ship under `lib/`. Adding `-Wl,-rpath-link` for GNU `ld` indirect-symbol resolution and `lib64/` probing is deferred to the Linux multi-platform change.
- **Dormant `is_msvc` flags (`/DNOMINMAX`, `/EHsc`, `/utf-8`)** → Untested until Windows CI and MSVC `.lib`/`bin/*.dll` linking are implemented; safely unreachable behind `platform.rs`'s fail-fast guard.
- **Bazel `cp_sat_doc_test` hardcodes `9.12+` dynamic flags** → Switching `MODULE.bazel` to OR-Tools `9.11` would require adjusting `cp_sat_doc_test`'s `-lprotobuf`/`-labsl_*` flags in `BUILD`.
