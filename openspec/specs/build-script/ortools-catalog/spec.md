# build-script/ortools-catalog Specification

## Purpose

Defines release catalog lookup, version normalization, custom archive overrides, upfront digest and archive-format validation, and target-compatibility fail-fast behavior for `--features download-ortools`. Runs only when `build-script/orchestration` leaves skip-C++ mode inactive, the target passes the C++ platform support guard (so Windows targets fail earlier there), and `ORTOOLS_PREFIX` is unset. Keeps the built-in `macos`/`aarch64` catalog aligned with `extensions.bzl`.

## Requirements

### Requirement: Version Normalization and Built-In Release Catalog

The resolver SHALL default `ORTOOLS_VERSION` to `9.15` when unset or blank, trim it, strip one leading lowercase `v`, and map `9.11.4210`, `9.12.4544`, `9.13.4784`, `9.14.6206`, `9.15.6755` to `9.11`–`9.15`. It MUST supply pinned archive and `.proto` URLs, SHA-256 digests, and strip prefixes for `macos`/`aarch64` (`9.11`–`9.15`) in lockstep with `extensions.bzl`. `ORTOOLS_ARCHIVE_STRIP_PREFIX` SHALL override the strip prefix for cataloged and custom URLs.

#### Scenario: Default version when ORTOOLS_VERSION is unset

- **WHEN** `ORTOOLS_VERSION` is unset or whitespace-only, `ORTOOLS_ARCHIVE_URL` is unset, and target is `macos`/`aarch64`
- **THEN** the resolver selects the built-in `9.15` catalog entry with its pinned archive URL, archive SHA-256, strip prefix, and matching `.proto` URLs and SHA-256 digests

#### Scenario: Leading lowercase v and full patch version normalization

- **WHEN** `ORTOOLS_VERSION` is set to `"  v9.11.4210  "` and target is `macos`/`aarch64`
- **THEN** the resolver normalizes the version to `9.11` and selects the `9.11` built-in catalog entry

#### Scenario: Strip prefix override applies to cataloged release

- **GIVEN** `ORTOOLS_ARCHIVE_URL` is unset and target matches a built-in `macos`/`aarch64` catalog entry
- **WHEN** `ORTOOLS_ARCHIVE_STRIP_PREFIX` is set to a non-empty relative path
- **THEN** the resolver overrides the catalog entry's default strip prefix with `ORTOOLS_ARCHIVE_STRIP_PREFIX`

#### Scenario: Catalog entry parity with Bazel

- **GIVEN** the built-in `macos`/`aarch64` entries for versions `9.11` through `9.15`
- **WHEN** compared with the built-in release catalog in `extensions.bzl`
- **THEN** each entry matches in archive URL, archive SHA-256, strip prefix, and both `.proto` URLs and SHA-256 digests

### Requirement: Supported Archive Format Validation

The resolver SHALL inspect only the URL path portion before any `?` or `#` separator using ASCII case-insensitive matching. It SHALL accept `.tar.gz` and `.tgz` archives, reject `.zip` archives with an error indicating Windows `.zip` archives are not yet supported, and reject all other extensions with an error naming the expected formats. Format validation MUST execute before acquiring a cache lock or initiating any network request.

#### Scenario: Tarball URLs with query strings or fragments

- **WHEN** an archive URL ends with `.tar.gz?token=abc` or `.TGZ#mirror`
- **THEN** format validation accepts the URL as a gzip-compressed tar archive

#### Scenario: Zip archive URL rejected upfront

- **WHEN** an archive URL path ends with `.zip`
- **THEN** resolution fails before locking or network I/O with an error stating `.zip` archives are not yet supported

#### Scenario: Unrecognized archive extension rejected upfront

- **WHEN** an archive URL path ends with `.tar.xz` or `.proto`
- **THEN** resolution fails before locking or network I/O with an error specifying `.tar.gz` or `.tgz` is expected

### Requirement: Custom Archive Overrides and Upfront Digest Validation

When `ORTOOLS_ARCHIVE_URL` is set, the resolver MUST require `ORTOOLS_ARCHIVE_SHA256` (64 ASCII hex chars, trimmed and lowercased) and validate digest and format before locking or network I/O. A `(normalized version, target OS, target arch)` catalog match SHALL reuse pinned `.proto` downloads and default strip prefix when `ORTOOLS_ARCHIVE_STRIP_PREFIX` is unset; otherwise it SHALL emit `cargo::warning=` and skip `.proto` downloads.

#### Scenario: Custom archive URL without SHA-256 fails fast

- **WHEN** `ORTOOLS_ARCHIVE_URL` is set and `ORTOOLS_ARCHIVE_SHA256` is unset or whitespace-only
- **THEN** resolution fails before locking or network I/O explaining `ORTOOLS_ARCHIVE_SHA256` is required with `ORTOOLS_ARCHIVE_URL`

#### Scenario: Malformed SHA-256 fails before HTTP

- **WHEN** `ORTOOLS_ARCHIVE_URL` is set with an `ORTOOLS_ARCHIVE_SHA256` that is not exactly 64 ASCII hex characters
- **THEN** resolution fails before locking or network I/O with an error indicating 64 hexadecimal characters are required

#### Scenario: Uppercase valid SHA-256 normalized to lowercase

- **GIVEN** `ORTOOLS_ARCHIVE_URL` is set to a valid `.tar.gz` URL
- **WHEN** `ORTOOLS_ARCHIVE_SHA256` contains 64 valid uppercase hex digits with surrounding whitespace
- **THEN** resolution accepts the digest and normalizes it to lowercase

#### Scenario: Custom URL matching a cataloged tuple reuses pinned protos

- **GIVEN** `ORTOOLS_ARCHIVE_URL` and a valid `ORTOOLS_ARCHIVE_SHA256` are set
- **WHEN** `(normalized ORTOOLS_VERSION, target OS, target arch)` matches a built-in catalog entry (including via the implicit default `ORTOOLS_VERSION=9.15`, reflecting current baseline coupling subject to future decoupling) and `ORTOOLS_ARCHIVE_STRIP_PREFIX` is unset
- **THEN** resolution reuses that catalog entry's pinned `.proto` downloads and default strip prefix

#### Scenario: Custom URL overriding strip prefix on a cataloged tuple

- **GIVEN** `ORTOOLS_ARCHIVE_URL`, a valid `ORTOOLS_ARCHIVE_SHA256`, and `ORTOOLS_ARCHIVE_STRIP_PREFIX` are set
- **WHEN** `(normalized ORTOOLS_VERSION, target OS, target arch)` matches a built-in catalog entry
- **THEN** resolution uses `ORTOOLS_ARCHIVE_STRIP_PREFIX` instead of the catalog entry's default strip prefix while still reusing its pinned `.proto` downloads

#### Scenario: Custom URL without a matching catalog entry warns and skips protos

- **GIVEN** `ORTOOLS_ARCHIVE_URL` and a valid `ORTOOLS_ARCHIVE_SHA256` are set
- **WHEN** `(normalized ORTOOLS_VERSION, target OS, target arch)` does not match any built-in catalog entry
- **THEN** resolution emits a `cargo::warning=` noting no catalog match and skips `.proto` downloads so proto resolution can fall back to workspace `src/*.proto` unless `ORTOOLS_CP_MODEL_PROTO` and `ORTOOLS_SAT_PARAMETERS_PROTO` are set

### Requirement: Unsupported Target and Linux musl Fail-Fast

When `ORTOOLS_ARCHIVE_URL` is unset, the resolver SHALL fail before locking or network I/O for Linux `musl` targets with an error noting official tarballs link against glibc and pointing to `ORTOOLS_PREFIX` or `ORTOOLS_ARCHIVE_URL` with `ORTOOLS_ARCHIVE_SHA256`. For any other uncataloged `(normalized version, target OS, target arch)`, it MUST fail listing the cataloged targets (`macos`/`aarch64`, `9.11`–`9.15`) and those override environment variables.

#### Scenario: Linux musl target without custom archive URL

- **WHEN** target OS is `linux`, target env is `musl`, and `ORTOOLS_ARCHIVE_URL` is unset
- **THEN** resolution fails before locking or network I/O explaining official release tarballs link against glibc
- **AND** the error suggests setting `ORTOOLS_PREFIX` or supplying both `ORTOOLS_ARCHIVE_URL` and `ORTOOLS_ARCHIVE_SHA256`

#### Scenario: Uncataloged target OS or architecture without custom archive URL

- **WHEN** `ORTOOLS_ARCHIVE_URL` is unset, `ORTOOLS_VERSION` is `9.15`, and target is `linux`/`x86_64`
- **THEN** resolution fails before locking or network I/O identifying the requested version, target OS, and target arch
- **AND** the error lists `macos`/`aarch64` versions `9.11`–`9.15` and suggests `ORTOOLS_PREFIX` or `ORTOOLS_ARCHIVE_URL` with `ORTOOLS_ARCHIVE_SHA256`

#### Scenario: Uncataloged version on a supported target without custom archive URL

- **WHEN** `ORTOOLS_ARCHIVE_URL` is unset, target is `macos`/`aarch64`, and `ORTOOLS_VERSION` is not in `9.11`–`9.15`
- **THEN** resolution fails before locking or network I/O identifying the requested version, target OS, and target arch
- **AND** the error lists `macos`/`aarch64` versions `9.11`–`9.15` and suggests `ORTOOLS_PREFIX` or `ORTOOLS_ARCHIVE_URL` with `ORTOOLS_ARCHIVE_SHA256`
