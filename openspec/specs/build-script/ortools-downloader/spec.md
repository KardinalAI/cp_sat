# build-script/ortools-downloader Specification

## Purpose

Defines zero-cost feature gating, resilient HTTP/HTTPS downloading with verify-before-extract SHA-256 integrity, safe archive extraction with symlink defenses, host-OS content-addressed caching, and OS advisory lock concurrency with atomic staging promotion for the opt-in `download-ortools` Cargo feature.

## Requirements

### Requirement: Zero-Cost Opt-In Feature Isolation

The crate SHALL keep `default = []` and `[package.metadata.docs.rs]` `features = []`, gating every downloader build-dependency as optional via `dep:` under `download-ortools`. Default Cargo, `docs.rs`, and default-feature Bazel builds MUST include zero optional `download-ortools` direct dependencies and zero downloader-exclusive crates (`flate2`, `rustls`, `sha2`, `tar`, `ureq`, `ring`). When enabled, decompression SHALL use pure-Rust gzip and TLS SHALL use `ring` without CMake, NASM, or zlib.

#### Scenario: Default and docs.rs builds omit downloader-exclusive dependencies

- **WHEN** the crate is built with default features or under `docs.rs` metadata settings
- **THEN** zero optional `download-ortools` direct dependencies are activated and `flate2`, `rustls`, `sha2`, `tar`, `ureq`, and `ring` are not compiled
- **AND** `tempfile` may still appear transitively via `prost-build`

#### Scenario: Bazel dependency graph excludes downloader-exclusive crates

- **GIVEN** the crate's default feature set is empty and downloader build-dependencies are optional under `download-ortools`
- **WHEN** Bazel builds the crate with default features
- **THEN** `cargo-bazel.lock.json` contains zero `flate2`, `rustls`, `sha2`, `tar`, `ureq`, or `ring` crates
- **AND** `tempfile` remains present only as a transitive dependency of `prost-build`

#### Scenario: Opt-in feature builds without native TLS or zlib toolchains

- **WHEN** the crate is built with `--features download-ortools`
- **THEN** archive decompression uses a pure-Rust gzip backend and TLS uses `ring` without invoking CMake, NASM, or zlib

### Requirement: Resilient HTTP/HTTPS Transport and Verify-Before-Extract Integrity

The downloader SHALL fetch over HTTP/HTTPS (catalog URLs use HTTPS; scheme restriction is not enforced on custom URLs or redirects) using the OS trust store, env proxies, timeouts (30s connect, 30s headers, 60s per-read), and a 1 GiB cap. It SHALL retry up to 3 attempts (`1s`, `2s` backoff) only on transient errors and HTTP `429`/`5xx`. It MUST stream to disk hashing SHA-256 in one pass, deleting the temp file and failing with expected and actual digests on mismatch before extraction.

#### Scenario: Valid download verified in a single streaming pass

- **WHEN** a download completes within the 1 GiB cap and its computed SHA-256 matches the expected digest
- **THEN** the artifact is retained on disk and proceeds to extraction without a separate full-file hashing read pass

#### Scenario: SHA-256 mismatch deletes file before extraction

- **WHEN** a completed download produces a SHA-256 digest different from the expected value
- **THEN** the temporary destination file is deleted
- **AND** the build fails without extracting, reporting both expected and actual digests

#### Scenario: Transient HTTP error retries with bounded exponential backoff

- **WHEN** an HTTP request returns status `503` on the first attempt and succeeds with a valid digest on the second
- **THEN** the downloader waits `1 s`, retries, and succeeds on the second attempt

#### Scenario: Transient error exhaustion fails after three attempts

- **WHEN** all 3 attempts fail with transient network/I/O errors or HTTP `429`/`5xx`
- **THEN** the downloader waits `1 s` after attempt 1 and `2 s` after attempt 2, removes any partial destination file, and fails after attempt 3

#### Scenario: Non-retryable HTTP status fails immediately

- **WHEN** an HTTP request returns a non-429 `4xx` status such as `404`
- **THEN** the downloader fails immediately without retrying

#### Scenario: Body exceeding 1 GiB cap fails immediately

- **WHEN** a response body exceeds 1 GiB while streaming to disk
- **THEN** the downloader deletes the partial destination file and fails immediately without retrying

### Requirement: Safe Archive Extraction, Prefix Detection, and Symlink Guards

The downloader SHALL extract multi-member `.tar.gz`/`.tgz` archives, stripping setuid/setgid/sticky bits while keeping standard permissions and symlinks. It SHALL reject `ORTOOLS_ARCHIVE_STRIP_PREFIX` values with `..`, root, or prefix components, resolve the SDK root (configured prefix, staging root, then child dirs with `include/` and `lib/`), and refuse writing `staging/protos`, `staging/protos/*.proto`, or `staging/.complete` over an extracted symlink.

#### Scenario: Valid tarball strips special mode bits and preserves executables and symlinks

- **GIVEN** a `.tar.gz` archive containing files with setuid, setgid, or sticky bits alongside executable `bin/protoc` and shared-library symlinks
- **WHEN** the archive is extracted into the staging directory
- **THEN** setuid, setgid, and sticky bits are stripped while standard executable permission bits and symlinks are preserved

#### Scenario: Unsafe strip prefix with parent, root, or prefix component rejected

- **WHEN** `ORTOOLS_ARCHIVE_STRIP_PREFIX` contains `..` (such as `../escape`), a root component (such as `/opt/ortools`), or a path prefix component (such as `C:\ortools`)
- **THEN** prefix detection fails with an error requiring a relative path without `..` or root components

#### Scenario: Staging root takes precedence over child directories

- **GIVEN** an extracted archive lacks `include/` and `lib/` at the configured relative prefix (or none is configured), and both the staging root and an immediate child directory contain `include/` and `lib/`
- **WHEN** prefix detection runs
- **THEN** the staging root (`.`) is selected before inspecting immediate child directories
- **AND** if only immediate child directories match (multiple matches have unspecified filesystem order), a matching child directory is selected

#### Scenario: Archive lacking include and lib directories fails

- **WHEN** neither the configured prefix, the staging root, nor any immediate child directory contains both `include/` and `lib/`
- **THEN** prefix detection fails with an error reporting the missing expected directories

#### Scenario: Symlink planted at staging metadata path blocks writes

- **WHEN** an extracted archive places a symlink at `staging/protos`, `staging/protos/cp_model.proto`, `staging/protos/sat_parameters.proto`, or `staging/.complete`
- **THEN** inspecting link metadata without following symlinks detects the symlink and the build refuses to write to that path

### Requirement: Host-OS Cache Root Selection and Content-Addressed Keying

The downloader SHALL choose the cache root as: (1) `ORTOOLS_CACHE_DIR` (hard error if creation fails; not write-probed upfront), (2) a writable host-OS default cache independent of `CARGO_CFG_TARGET_OS`, or (3) `$OUT_DIR/ortools-cache`. Cache entry names MUST follow `v<normalized_version>-<target_os>-<target_arch>-<first_12_hex_of_sha256>`, interpolating the normalized version label directly (unsafe path-character validation is not yet enforced).

#### Scenario: Explicit ORTOOLS_CACHE_DIR succeeds and takes precedence

- **WHEN** `ORTOOLS_CACHE_DIR` is set to a valid creatable directory path
- **THEN** cache selection creates it if absent and uses it instead of the host OS default cache or `$OUT_DIR/ortools-cache`

#### Scenario: Uncreatable ORTOOLS_CACHE_DIR fails hard

- **WHEN** `ORTOOLS_CACHE_DIR` is set to a path that cannot be created
- **THEN** cache selection fails immediately without falling back to host default or `$OUT_DIR/ortools-cache`

#### Scenario: Cross-compilation uses build host cache directory

- **GIVEN** `ORTOOLS_CACHE_DIR` is unset and the host default cache directory is writable
- **WHEN** building for a target OS different from the build host OS
- **THEN** the cache root uses the build host OS default directory rather than `CARGO_CFG_TARGET_OS`
- **AND** the host default path is `$HOME/Library/Caches/cp_sat/ortools` on macOS, `%LOCALAPPDATA%\cp_sat\ortools` on Windows, or `$XDG_CACHE_HOME/cp_sat/ortools` (else `$HOME/.cache/cp_sat/ortools`) on other Unix

#### Scenario: Missing host cache env vars or unwritable host cache falls back to OUT_DIR

- **GIVEN** `ORTOOLS_CACHE_DIR` is unset
- **WHEN** the host OS cache environment variables are unset or the host default directory cannot be created or written to
- **THEN** the cache root falls back to `$OUT_DIR/ortools-cache`

#### Scenario: Content-addressed cache entry naming

- **WHEN** resolving a normalized version, target OS, target arch, and archive SHA-256
- **THEN** the cache entry directory is named `v<normalized_version>-<target_os>-<target_arch>-<first_12_hex_of_sha256>`

### Requirement: OS Advisory Locking, Atomic Staging Promotion, and Cache Validation

On a valid cached entry, the downloader SHALL return without locking or network I/O. On a miss, it MUST acquire an exclusive OS advisory lock on persistent, non-unlinked `<cache_root>/<entry>.lock`, re-check completion, and stage inside `<cache_root>` (auto-cleaned on failure). Before atomic rename, it SHALL write `.complete` and clear any stale entry without following symlinks. After rename, it SHALL disarm staging cleanup (no explicit directory `fsync`) and validate the finalized entry.

#### Scenario: Warm cache hit skips locking and network I/O

- **GIVEN** the cache entry directory contains a valid `.complete` marker pointing to a relative prefix with `include/` and `lib/`
- **WHEN** the downloader runs for that entry
- **THEN** it returns the cached SDK immediately without acquiring the `.lock` file or making HTTP requests

#### Scenario: Concurrent cold builds serialize on a persistent lock file

- **WHEN** two builds request the same uncached entry concurrently
- **THEN** both synchronize on the same `<cache_root>/<entry>.lock` file and the lock file remains on disk after release
- **AND** the first build completes and populates the entry, and the second build observes the completed entry upon re-checking

#### Scenario: Failed staging or rename cleans up staging directory

- **WHEN** download, extraction, prefix detection, marker writing, or atomic rename fails
- **THEN** the temporary staging directory is automatically removed before returning the error

#### Scenario: Stale regular file, directory, or dangling symlink cleared before atomic rename

- **GIVEN** a stale regular file, directory, or dangling symlink exists at the target cache entry path
- **WHEN** promotion begins after writing `staging/.complete`
- **THEN** the stale path is inspected without following symlinks and removed cleanly before renaming the staging directory into place

#### Scenario: Corrupted completion marker triggers cache miss and replacement

- **WHEN** a cache entry's `.complete` file is empty or contains `..`, a root component, or a prefix component
- **THEN** the entry is rejected as a cache miss
- **AND** the downloader acquires the lock, re-downloads into staging, clears the stale entry, and atomically replaces it

#### Scenario: Missing cached protos warns and falls back to workspace paths

- **GIVEN** a valid cached entry has `include/` and `lib/` but lacks `protos/cp_model.proto` or `protos/sat_parameters.proto`
- **WHEN** the cached entry is loaded
- **THEN** a `cargo::warning=` is emitted and workspace `src/cp_model.proto` and `src/sat_parameters.proto` paths are returned
- **AND** in the current baseline those fallback paths are returned in the cached-proto slot (see `build-script/orchestration`), suppressing `rerun-if-changed` on `src/*.proto` and emitting a second warning on uncataloged custom URLs or even when `ORTOOLS_*_PROTO` env overrides are set
