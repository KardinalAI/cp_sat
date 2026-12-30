# build-script/ortools-catalog Design

## Context

This document explains how [spec.md](spec.md) is implemented in `build_script/downloader/catalog.rs`, which runs only when `--features download-ortools` is enabled, `build-script/orchestration` leaves skip-C++ mode inactive and passes the target C++ platform support guard, and `ORTOOLS_PREFIX` is unset.

The built-in `macos`/`aarch64` release catalog (`9.11`–`9.15`, default `9.15`) mirrors the release table in `extensions.bzl` so Cargo and Bazel builds pin identical archives and `.proto` schemas. See [spec.md](spec.md) for the normative behavioral contract.

## Goals / Non-Goals

**Goals:**
- Provide deterministic, zero-extra-dependency release lookup and SHA-256 pinning for `macos`/`aarch64` (`9.11`–`9.15`).
- Reject invalid SHA-256 digests, unsupported archive formats, Linux `musl` (without custom URL), and uncataloged targets/versions *before* acquiring cache locks or opening network connections.
- Keep an explicit extensibility seam (`ArchiveFormat`) for future `.zip` Windows archives and multi-platform catalog entries.

**Non-Goals:**
- Built-in release entries for Linux distros, macOS `x86_64`, or Windows `x86_64` (deferred to multi-platform follow-up).
- Extracting a single-source `ortools-catalog.json` shared with `extensions.bzl` (deferred to its own follow-up PR).

## Decisions

### 1. Static compile-time `CATALOG` table mirrored with `extensions.bzl`
- **Choice:** Store the 5 verified `macos`/`aarch64` releases in a static `const CATALOG: &[ReleaseSpec]` slice in `catalog.rs`, kept in lockstep with `extensions.bzl`.
- **Rationale:** Zero JSON parsing dependency (`serde`/`serde_json`) in this refactor, instant compile-time lookup, and zero risk of malformed runtime data files inside published crates.
- **Alternatives considered:**
  - Single-source `ortools-catalog.json` (parsed via Starlark `json.decode` in Bazel and `serde_json` in Cargo): deferred to a dedicated follow-up PR so the build-script refactor stays focused and small.

### 2. Explicit patch-version alias map in `normalize_version`
- **Choice:** Trim whitespace, strip at most one leading lowercase `'v'`, and map only the 5 exact pinned build numbers (`9.11.4210`, `9.12.4544`, `9.13.4784`, `9.14.6206`, `9.15.6755`) to their minor release keys (`9.11`–`9.15`).
- **Rationale:** Avoids heuristic prefix matching that could silently map an unknown patch release to the wrong checksum and download an unintended archive.

### 3. Upfront `ArchiveFormat` and 64-hex SHA-256 validation
- **Choice:** Parse archive format via `ArchiveFormat::from_url` (stripping `?` query strings and `#` fragments before ASCII case-insensitive suffix matching; accepting `.tar.gz`/`.tgz`, failing fast on `.zip` and unknown extensions) and validate every SHA-256 (custom and catalog) via `validate_sha256_hex` (64 ASCII hex characters, lowercased).
- **Rationale:** Previously, a malformed `ORTOOLS_ARCHIVE_SHA256` failed only *after* downloading the full ~150–200 MB archive. `ArchiveFormat` provides a single enum seam to add `Zip` later without rewriting orchestration.

### 4. Custom `ORTOOLS_ARCHIVE_URL` evaluated before `target.is_musl()`
- **Choice:** Resolve custom `ORTOOLS_ARCHIVE_URL` + mandatory `ORTOOLS_ARCHIVE_SHA256` *before* rejecting Linux `musl`. Honor `ORTOOLS_ARCHIVE_STRIP_PREFIX` for both cataloged and custom archive URLs.
- **Rationale:** Allows users who host a custom `musl`-linked OR-Tools tarball to use `download-ortools`, while failing fast with glibc remediation when no custom URL is supplied.

## Risks / Trade-offs

- **Dual-file catalog drift (`catalog.rs` <-> `extensions.bzl`)** → All 5 entries currently match byte-for-byte; mitigated permanently in the planned `ortools-catalog.json` follow-up PR.
- **Custom `ORTOOLS_ARCHIVE_URL` coupling to default `ORTOOLS_VERSION=9.15`** → On `macos`/`aarch64`, setting `ORTOOLS_ARCHIVE_URL` without `ORTOOLS_VERSION` defaults to `9.15`, matches the catalog entry, and downloads `9.15` protos and default `strip_prefix` for the custom archive. Tracked for follow-up decoupling (alongside warning/erroring when `ORTOOLS_ARCHIVE_SHA256` is set without `ORTOOLS_ARCHIVE_URL`).
- **Unsanitized `ORTOOLS_VERSION` in `version_label`** → Custom versions are passed through directly into cache entry names; rejecting path separators and `..` is tracked as a P0 follow-up hardening item.
- **OS-runner-coupled macOS filenames** → Google embeds the builder macOS version in archive names (`macOS-14.6.1`, `macOS-15.3.1`, `macOS-15.5`, `macOS-26.2`), so URLs cannot be templated blindly from version strings alone.
- **Uppercase `'V'` prefix not stripped** → `normalize_version` strips only lowercase `'v'`; trivial follow-up if needed.
