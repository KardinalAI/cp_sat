# build-script/ortools-linking Specification

## Purpose

Governs C++20 compilation of the `cxx` FFI bridge against an OR-Tools SDK, CMake compile-definition discovery with defaults fallback, system header inclusion, GNU `ld`-safe library link ordering across OR-Tools `9.11` and `9.12+` layouts, and Cargo runtime library search path configuration. Linking runs only when `build-script/orchestration` leaves skip-C++ mode inactive and passes the target C++ platform support guard (Windows fails fast there).

## Requirements

### Requirement: C++20 FFI Bridge Compilation

When `build-script/orchestration` runs a C++ build on a supported non-Windows target, the build script SHALL compile the `cxx` bridge generated from `src/ffi.rs` together with `src/cp-sat-wrapper.cc` using the C++20 standard into the `cp_sat_wrapper` static library. When C++ compilation fails, it MUST return a structured build error for reporting by `build-script/orchestration`.

#### Scenario: Valid SDK compiles static wrapper library

- **GIVEN** a supported non-Windows target and a valid OR-Tools SDK prefix containing `include/` and `lib/`
- **WHEN** the build script executes C++ compilation
- **THEN** it compiles the generated `src/ffi.rs` bridge and `src/cp-sat-wrapper.cc` with C++20 enabled into the `cp_sat_wrapper` static library

#### Scenario: Compiler failure propagates as a structured error

- **GIVEN** C++ compilation fails due to missing headers, incompatible flags, or compiler errors
- **WHEN** the build script attempts to build `cp_sat_wrapper`
- **THEN** it returns a structured build error without panicking for reporting by `build-script/orchestration`

### Requirement: CMake Compile-Definition Discovery with Fallback

The build script SHALL parse quoted `INTERFACE_COMPILE_DEFINITIONS` inside a multi-line `set_target_properties(ortools::ortools PROPERTIES ...)` block in `<prefix>/lib/cmake/ortools/ortoolsTargets.cmake`, splitting on `;`, skipping empty, empty-key (`=val`), and `$<...>` tokens, and applying `KEY=VALUE` or bare `KEY` defines. When absent or yielding no definitions, it MUST fall back to `OR_PROTO_DLL=` and the built-in `USE_*` solver defines.

#### Scenario: Valid CMake target definitions are applied

- **GIVEN** `<prefix>/lib/cmake/ortools/ortoolsTargets.cmake` defines `INTERFACE_COMPILE_DEFINITIONS "OR_PROTO_DLL=;USE_GLOP;FOO=bar"` under `set_target_properties(ortools::ortools PROPERTIES ...)`
- **WHEN** the build script configures the C++ compiler
- **THEN** it passes `OR_PROTO_DLL=` (empty expansion), bare `USE_GLOP`, and `FOO=bar` (unquoted value) as preprocessor definitions

#### Scenario: Generator expressions and empty tokens are skipped

- **GIVEN** `INTERFACE_COMPILE_DEFINITIONS` contains empty entries, whitespace-only entries, empty-key entries such as `=value`, or CMake generator expressions such as `$<TARGET_PROPERTY:...>`
- **WHEN** the build script parses compile definitions
- **THEN** those tokens are skipped without corrupting valid `KEY=VALUE` or bare `KEY` definitions

#### Scenario: Missing or empty CMake metadata falls back to defaults

- **GIVEN** `<prefix>/lib/cmake/ortools/ortoolsTargets.cmake` is missing, unreadable, lacks `INTERFACE_COMPILE_DEFINITIONS` under `ortools::ortools`, or yields no valid tokens
- **WHEN** the build script configures the C++ compiler
- **THEN** it applies the fallback definitions `OR_PROTO_DLL=` (empty expansion), `USE_BOP`, `USE_CBC`, `USE_CLP`, `USE_GLOP`, `USE_HIGHS`, `USE_MATH_OPT`, `USE_PDLP`, and `USE_SCIP`

### Requirement: System Header Inclusion

On supported non-MSVC toolchains, the build script SHALL pass `<prefix>/include` to the C++ compiler using `-isystem` so warnings originating inside third-party OR-Tools, Protobuf, and Abseil headers do not fail downstream builds.

#### Scenario: Non-MSVC compiler includes OR-Tools headers as system headers

- **GIVEN** a supported non-MSVC toolchain (such as Clang or GCC on macOS or Linux)
- **WHEN** the build script configures the C++ wrapper compilation
- **THEN** it passes `-isystem <prefix>/include` rather than a regular `-I` include flag

### Requirement: Release SDK NDEBUG ABI Parity

When compiling `cp_sat_wrapper` against an OR-Tools SDK that is not a debug-only CMake installation (`ortoolsTargets-debug.cmake` absent or a release-mode CMake target file also present), the build script SHALL define `NDEBUG` unless already supplied by CMake compile definitions, matching the release ABI of prebuilt OR-Tools headers such as `TimeLimit`.

#### Scenario: Release or unannotated SDK defines NDEBUG

- **GIVEN** an OR-Tools SDK whose `lib/cmake/ortools/` contains `ortoolsTargets-release.cmake` (or lacks `ortoolsTargets-debug.cmake`) and whose compile definitions omit `NDEBUG`
- **WHEN** the build script configures the C++ wrapper compilation
- **THEN** it defines `NDEBUG` for the C++ compilation

#### Scenario: Debug-only CMake SDK omits forced NDEBUG

- **GIVEN** an OR-Tools SDK whose `lib/cmake/ortools/` contains `ortoolsTargets-debug.cmake` and no release-mode target file (`release`, `relwithdebinfo`, or `minsizerel`), and whose compile definitions omit `NDEBUG`
- **WHEN** the build script configures the C++ wrapper compilation
- **THEN** it does not force `NDEBUG`

### Requirement: GNU ld-Safe Link Order and Protobuf/Abseil Layout Adaptation

The build script SHALL emit `cargo::rustc-link-search=native=<prefix>/lib` and `cargo::rustc-link-lib=dylib=ortools` before `protobuf` and Abseil libraries. If `<prefix>/lib/libprotobuf.a` exists (OR-Tools `<= 9.11`), it MUST emit `static=protobuf` and no Abseil libraries; otherwise (OR-Tools `9.12+`), it MUST emit `dylib=protobuf` followed by `dylib=<lib>` for each library in the curated 12-library Abseil link set present as `lib<lib>.dylib` or `lib<lib>.so` in `<prefix>/lib`.

#### Scenario: OR-Tools 9.11 or earlier layout links static protobuf

- **GIVEN** `<prefix>/lib/libprotobuf.a` exists in the resolved SDK
- **WHEN** the build script emits linker directives
- **THEN** it emits `cargo::rustc-link-search=native=<prefix>/lib`
- **AND** it emits `cargo::rustc-link-lib=dylib=ortools` followed by `cargo::rustc-link-lib=static=protobuf` with no Abseil dylib directives

#### Scenario: OR-Tools 9.12+ layout links dynamic protobuf and present Abseil libraries

- **GIVEN** `<prefix>/lib/libprotobuf.a` does not exist and `<prefix>/lib` contains `libabsl_raw_hash_set.dylib` (or `.so`) while another curated Abseil library is absent
- **WHEN** the build script emits linker directives
- **THEN** it emits `cargo::rustc-link-search=native=<prefix>/lib`, then `cargo::rustc-link-lib=dylib=ortools`, then `cargo::rustc-link-lib=dylib=protobuf`
- **AND** it emits `cargo::rustc-link-lib=dylib=absl_raw_hash_set` while omitting the absent Abseil library
- **AND** the curated 12-library Abseil link set consists of `absl_raw_hash_set`, `absl_raw_logging_internal`, `absl_time`, `absl_hash`, `absl_log_internal_message`, `absl_log_internal_check_op`, `absl_flags_internal`, `absl_flags_reflection`, `absl_strings`, `absl_status`, `absl_statusor`, and `absl_synchronization`

### Requirement: Runtime Library Search Path (rpath)

On supported non-MSVC toolchains, the build script SHALL emit `cargo::rustc-link-arg=-Wl,-rpath,<prefix>/lib` so this crate's Cargo binaries and tests locate OR-Tools shared libraries at runtime. Cargo does not automatically propagate `rustc-link-arg` directives to downstream dependent crates.

#### Scenario: Non-MSVC build embeds rpath for crate targets

- **GIVEN** a supported non-MSVC toolchain and resolved OR-Tools prefix `<prefix>`
- **WHEN** the build script finishes linking configuration
- **THEN** it emits `cargo::rustc-link-arg=-Wl,-rpath,<prefix>/lib`

#### Scenario: Bazel doc test configures rpath and dynamic libs explicitly

- **GIVEN** Bazel builds and executes `cp_sat_doc_test`
- **WHEN** `BUILD` configures rustdoc linking for the doc test target
- **THEN** `cp_sat_doc_test` explicitly passes `-Lnative`, `-lortools`/`-lprotobuf`/`-labsl_*` (assuming the OR-Tools `9.12+` dynamic layout), and `-Wl,-rpath,...` in `BUILD`
- **AND** regular Bazel targets inherit runtime libraries via `CcInfo` soname staging
