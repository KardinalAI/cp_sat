# build-script/orchestration Specification

## Purpose

Governs build-script lifecycle orchestration for `cp_sat`, including environment variable parsing, skip-C++ mode for `docs.rs` and Bazel, target C++ platform gating, OR-Tools SDK resolution precedence, protobuf schema and compiler selection, incremental rebuild tracking, and structured Cargo error reporting.

## Requirements

### Requirement: Environment Variable Parsing

The build script SHALL trim leading and trailing whitespace on every user-configurable environment variable, treating unset, empty, and whitespace-only values as unset. Boolean flags (`DOCS_RS` and `BAZEL_SKIP_CPP`) MUST evaluate to `false` when unset or when the trimmed value is `0`, `false`, `no`, or `off` (ASCII case-insensitive), and to `true` for all other non-empty values.

#### Scenario: Whitespace-trimmed false boolean flag

- **WHEN** `DOCS_RS` is set to `"  FALSE  "`
- **THEN** the build script evaluates `DOCS_RS` as `false`
- **AND** it proceeds with normal C++ build orchestration unless `BAZEL_SKIP_CPP` is truthy

#### Scenario: Numeric and uppercase boolean flags

- **WHEN** `BAZEL_SKIP_CPP` is set to `"1"`
- **THEN** the build script evaluates `BAZEL_SKIP_CPP` as `true`
- **AND** values `"0"`, `"FALSE"`, `"NO"`, and `"OFF"` evaluate to `false`

#### Scenario: Whitespace-only path variable treated as unset

- **WHEN** `ORTOOLS_PREFIX` is set to `"   "`
- **THEN** the build script treats `ORTOOLS_PREFIX` as unset
- **AND** it continues to the next SDK resolution step instead of failing validation on a blank path

### Requirement: Skip-C++ Build Mode

When either `DOCS_RS` or `BAZEL_SKIP_CPP` evaluates to `true`, the build script MUST bypass the target C++ platform support guard, OR-Tools SDK resolution, C++ compilation, and linker directive emission, executing only `.proto` schema compilation. This mode supports offline `docs.rs` documentation builds and hermetic Bazel `//:proto_build_script` builds.

#### Scenario: Offline docs.rs build skips C++ work

- **GIVEN** `DOCS_RS=1` and no `ORTOOLS_PREFIX` or `ORTOOLS_*_PROTO` overrides
- **WHEN** the build script runs
- **THEN** it skips target C++ validation, SDK resolution, C++ compilation, and linker directives
- **AND** it compiles the workspace `src/cp_model.proto` and `src/sat_parameters.proto` definitions

#### Scenario: Hermetic Bazel proto build

- **GIVEN** `BAZEL_SKIP_CPP=1`, `ORTOOLS_CP_MODEL_PROTO`, `ORTOOLS_SAT_PARAMETERS_PROTO`, and `PROTOC` are set (matching `//:proto_build_script` in `BUILD`)
- **WHEN** the build script runs
- **THEN** it skips SDK resolution and C++ compilation
- **AND** it compiles the specified `.proto` files using the supplied `PROTOC` executable

#### Scenario: Explicit false flag runs normal C++ build

- **GIVEN** `DOCS_RS=0` and `BAZEL_SKIP_CPP` is unset
- **WHEN** the build script runs on a supported target
- **THEN** skip-C++ mode is inactive and the build script performs full SDK resolution, C++ compilation, and linking

### Requirement: Target C++ Platform Support Guard

The build script SHALL determine the target OS, architecture, and environment from `CARGO_CFG_TARGET_OS`, `CARGO_CFG_TARGET_ARCH`, and `CARGO_CFG_TARGET_ENV` rather than the host platform. When skip-C++ mode is inactive and the target OS is `windows`, the build script MUST fail fast before SDK resolution with a diagnostic naming the target OS, architecture, and environment.

#### Scenario: Windows target fails fast in C++ mode

- **GIVEN** skip-C++ mode is inactive and `CARGO_CFG_TARGET_OS=windows` (e.g., `x86_64` / `msvc`)
- **WHEN** the build script runs
- **THEN** it fails before SDK resolution or any download attempt
- **AND** the error message identifies the target OS, architecture, and environment and explains that Windows MSVC linking and runtime DLL staging are not yet supported

#### Scenario: Windows target succeeds in skip-C++ mode

- **GIVEN** `DOCS_RS=1` (or `BAZEL_SKIP_CPP=1`) and `CARGO_CFG_TARGET_OS=windows`
- **WHEN** the build script runs
- **THEN** the target C++ platform support guard is bypassed and `.proto` compilation proceeds

#### Scenario: macOS and Linux targets proceed

- **GIVEN** skip-C++ mode is inactive and `CARGO_CFG_TARGET_OS` is `macos` or `linux`
- **WHEN** the build script runs
- **THEN** the target C++ platform support guard passes and execution proceeds to SDK resolution

### Requirement: OR-Tools SDK Resolution Precedence

When skip-C++ mode is inactive, the build script SHALL resolve the OR-Tools SDK in strict order: (1) `ORTOOLS_PREFIX`, which MUST contain both `include/` and `lib/` directories and fails fast without fallback if invalid; (2) the `download-ortools` subsystem when that Cargo feature is enabled; (3) `/opt/ortools`, emitting a `cargo::warning=` directive if `/opt/ortools/include` is absent.

#### Scenario: ORTOOLS_PREFIX supersedes download-ortools

- **GIVEN** the crate is built with `--features download-ortools` and `ORTOOLS_PREFIX` points to a directory containing both `include/` and `lib/`
- **WHEN** the build script resolves the SDK
- **THEN** it uses `ORTOOLS_PREFIX` and does not invoke the downloader subsystem

#### Scenario: Invalid ORTOOLS_PREFIX fails without fallback

- **GIVEN** `ORTOOLS_PREFIX` points to a directory missing `include/` or `lib/` (even when `download-ortools` is enabled)
- **WHEN** the build script resolves the SDK
- **THEN** it fails immediately with a diagnostic naming the invalid `ORTOOLS_PREFIX` path and expected `include/` and `lib/` directories
- **AND** it does not fall back to downloading or `/opt/ortools`

#### Scenario: Default prefix warns when include directory is missing

- **GIVEN** `download-ortools` is disabled, `ORTOOLS_PREFIX` is unset, and `/opt/ortools/include` does not exist
- **WHEN** the build script resolves the SDK
- **THEN** it emits a `cargo::warning=` directive noting the missing directory and recommending `ORTOOLS_PREFIX` or `--features download-ortools`
- **AND** it continues using `/opt/ortools` as the SDK prefix

### Requirement: Protobuf Schema Path Resolution

The build script SHALL resolve `cp_model.proto` and `sat_parameters.proto` in strict order: (1) explicit `ORTOOLS_CP_MODEL_PROTO` and `ORTOOLS_SAT_PARAMETERS_PROTO`, failing fast if only one is set; (2) cached downloaded SDK proto paths when provided; (3) workspace `src/cp_model.proto` and `src/sat_parameters.proto`. Paths without a parent directory (e.g., `/`) MUST fail validation; empty parents normalize to `.`, and include directories MUST be deduplicated in order.

#### Scenario: Partial env override fails fast

- **GIVEN** `ORTOOLS_CP_MODEL_PROTO` is set and `ORTOOLS_SAT_PARAMETERS_PROTO` is unset (or vice versa)
- **WHEN** the build script resolves protobuf schema paths
- **THEN** it fails with an error explaining that both variables must be set together

#### Scenario: Explicit overrides in the same directory deduplicate include paths

- **GIVEN** `ORTOOLS_CP_MODEL_PROTO=/custom/protos/cp_model.proto` and `ORTOOLS_SAT_PARAMETERS_PROTO=/custom/protos/sat_parameters.proto`
- **WHEN** the build script resolves protobuf schema paths
- **THEN** it compiles both specified files with a single include directory `/custom/protos`

#### Scenario: Bare filename normalizes parent directory to dot

- **GIVEN** `ORTOOLS_CP_MODEL_PROTO=cp_model.proto` and `ORTOOLS_SAT_PARAMETERS_PROTO=sat_parameters.proto`
- **WHEN** the build script resolves protobuf schema paths
- **THEN** the empty parent directory normalizes to `.`
- **AND** protobuf codegen receives a single deduplicated include directory `.`

#### Scenario: Distinct directories pass both include paths in order

- **GIVEN** `ORTOOLS_CP_MODEL_PROTO=/dir_a/cp_model.proto` and `ORTOOLS_SAT_PARAMETERS_PROTO=/dir_b/sat_parameters.proto`
- **WHEN** the build script resolves protobuf schema paths
- **THEN** protobuf codegen receives both `/dir_a` and `/dir_b` as include directories in that order

#### Scenario: Workspace fallback when no overrides or downloaded protos exist

- **GIVEN** neither `ORTOOLS_*_PROTO` variable is set and no downloaded SDK proto paths were returned
- **WHEN** the build script resolves protobuf schema paths
- **THEN** it uses `src/cp_model.proto` and `src/sat_parameters.proto` with include directory `src`

#### Scenario: Proto path without a parent directory fails validation

- **GIVEN** `ORTOOLS_CP_MODEL_PROTO=/` and `ORTOOLS_SAT_PARAMETERS_PROTO=/dir/sat_parameters.proto`
- **WHEN** the build script resolves protobuf schema paths
- **THEN** it fails validation with an error identifying the variable or proto label whose path has no parent directory

### Requirement: Protobuf Compiler Selection

When `PROTOC` is set to a non-empty value, the build script SHALL honor it over any bundled SDK compiler. Otherwise, when an SDK is resolved and either `HOST` equals `TARGET` or one of them is unset, the build script SHALL use `<sdk_prefix>/bin/protoc<host_exe_suffix>` if it exists as a file (following symlinks). During cross-compilation (`HOST` != `TARGET`), it MUST NOT execute the target SDK's bundled `protoc`.

#### Scenario: Explicit PROTOC takes priority

- **GIVEN** `PROTOC` is set to a non-empty path and a resolved SDK also provides `bin/protoc`
- **WHEN** the build script configures protobuf codegen
- **THEN** it leaves `PROTOC` in effect and does not override it with the bundled SDK binary

#### Scenario: Native build uses bundled SDK protoc

- **GIVEN** `PROTOC` is unset, `HOST` equals `TARGET`, and `<sdk_prefix>/bin/protoc` exists as a file (following symlinks)
- **WHEN** the build script configures protobuf codegen
- **THEN** it configures protobuf codegen to invoke `<sdk_prefix>/bin/protoc`

#### Scenario: Cross-compilation skips target SDK protoc

- **GIVEN** `PROTOC` is unset, `HOST` and `TARGET` are both set and unequal, and `<sdk_prefix>/bin/protoc` exists
- **WHEN** the build script configures protobuf codegen
- **THEN** it does not select the target SDK's bundled `protoc`

### Requirement: Cargo Directives, Rebuild Tracking, and Structured Error Reporting

The build script MUST emit only modern `cargo::` directives, register `rerun-if-*` directives before validation or SDK resolution, and watch C++ sources only when C++ builds run. It SHALL watch base env vars, feature-gated downloader/cache env vars (excluding proxy vars), and explicit or workspace `.proto` files (not immutable cached SDK protos). Failures MUST emit each message line via `cargo::error=` without panicking and exit non-zero.

#### Scenario: Skip-C++ mode omits C++ source file watches

- **GIVEN** `DOCS_RS=1` or `BAZEL_SKIP_CPP=1`
- **WHEN** the build script emits rerun directives
- **THEN** it omits `cargo::rerun-if-changed` for `src/ffi.rs`, `src/cp-sat-wrapper.h`, and `src/cp-sat-wrapper.cc`
- **AND** it still emits `cargo::rerun-if-env-changed` for `BAZEL_SKIP_CPP`, `DOCS_RS`, `ORTOOLS_CP_MODEL_PROTO`, `ORTOOLS_PREFIX`, `ORTOOLS_SAT_PARAMETERS_PROTO`, and `PROTOC`

#### Scenario: Feature-gated env watches exclude proxy variables

- **GIVEN** the crate is built with `--features download-ortools`
- **WHEN** the build script emits rerun directives
- **THEN** it emits `cargo::rerun-if-env-changed` for `HOME`, `LOCALAPPDATA`, `ORTOOLS_ARCHIVE_SHA256`, `ORTOOLS_ARCHIVE_STRIP_PREFIX`, `ORTOOLS_ARCHIVE_URL`, `ORTOOLS_CACHE_DIR`, `ORTOOLS_VERSION`, and `XDG_CACHE_HOME`
- **AND** it does not emit `cargo::rerun-if-env-changed` for proxy variables such as `HTTP_PROXY`, `HTTPS_PROXY`, `ALL_PROXY`, or `NO_PROXY`

#### Scenario: Explicit and workspace protos are watched

- **WHEN** `.proto` files are resolved from explicit `ORTOOLS_*_PROTO` variables or workspace `src/*.proto` (with no downloaded SDK entry)
- **THEN** the build script emits `cargo::rerun-if-changed` for both resolved `.proto` paths

#### Scenario: Immutable cached SDK protos are not watched

- **WHEN** `.proto` files are resolved from a downloaded SDK cache entry
- **THEN** the build script omits `cargo::rerun-if-changed` for those cached `.proto` paths
- **AND** if a cached entry is missing `protos/`, the fallback workspace `src/*.proto` paths are currently returned through the cached-proto slot and are therefore not watched (tracked for follow-up hardening)

#### Scenario: Build failure uses structured error directives without panicking

- **WHEN** validation, SDK resolution, protobuf compilation, or C++ compilation fails (including multi-line error messages)
- **THEN** the build script emits each line via `cargo::error=<line>` using modern `cargo::` syntax
- **AND** it returns a non-zero exit status without panicking or duplicating diagnostics to stderr
