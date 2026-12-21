"""Bzlmod extension to download prebuilt Google OR-Tools and matching .proto schemas."""

_DEFAULT_ORTOOLS_VERSION = "9.15"

# Verified macOS arm64 C++ release archives and matching GitHub tag .proto files.
_ORTOOLS_RELEASES = {
    "9.11": struct(
        archive_url = "https://github.com/google/or-tools/releases/download/v9.11/or-tools_arm64_macOS-14.6.1_cpp_v9.11.4210.tar.gz",
        archive_sha256 = "a106668eb1975c1672874ef24b4f8e2e56669467a63349e5ea8ef5419814c31b",
        strip_prefix = "or-tools_arm64_macOS-14.6.1_cpp_v9.11.4210",
        cp_model_proto_url = "https://raw.githubusercontent.com/google/or-tools/v9.11/ortools/sat/cp_model.proto",
        cp_model_proto_sha256 = "c46475b963d189b5b32356f34571b952ed4f98430e08245e884f8132d05874aa",
        sat_parameters_proto_url = "https://raw.githubusercontent.com/google/or-tools/v9.11/ortools/sat/sat_parameters.proto",
        sat_parameters_proto_sha256 = "e0671dfdebd10d04441bcdf175465c09950a6e6aeb71ef32c4a59313ada10af5",
    ),
    "9.12": struct(
        archive_url = "https://github.com/google/or-tools/releases/download/v9.12/or-tools_arm64_macOS-15.3.1_cpp_v9.12.4544.tar.gz",
        archive_sha256 = "02f89e54bd8d86e6e069f843aeed10a444ff329052e5a7fd732c5e4ec4f845fb",
        strip_prefix = "or-tools_arm64_macOS-15.3.1_cpp_v9.12.4544",
        cp_model_proto_url = "https://raw.githubusercontent.com/google/or-tools/v9.12/ortools/sat/cp_model.proto",
        cp_model_proto_sha256 = "661368b3b65161490b33a7c7391c6c02b19af5acfe50cdb44cda1a6562927ea1",
        sat_parameters_proto_url = "https://raw.githubusercontent.com/google/or-tools/v9.12/ortools/sat/sat_parameters.proto",
        sat_parameters_proto_sha256 = "724c0cd97abe2e196e3d34ef7ec4e4f0644b48aa5d933140a3b66e3ffee908b7",
    ),
    "9.13": struct(
        archive_url = "https://github.com/google/or-tools/releases/download/v9.13/or-tools_arm64_macOS-15.5_cpp_v9.13.4784.tar.gz",
        archive_sha256 = "9d1911f038031623e761ffb3cd31f60a533c0910c334bf6543d7b0ae6b75e077",
        strip_prefix = "or-tools_arm64_macOS-15.5_cpp_v9.13.4784",
        cp_model_proto_url = "https://raw.githubusercontent.com/google/or-tools/v9.13/ortools/sat/cp_model.proto",
        cp_model_proto_sha256 = "6f4081e16c00f2ae48affdbca6448e74115a117d8fa70d5cbd968fb81b38f756",
        sat_parameters_proto_url = "https://raw.githubusercontent.com/google/or-tools/v9.13/ortools/sat/sat_parameters.proto",
        sat_parameters_proto_sha256 = "632c8425394710255ae29f82ea5027ae335a916b7c6db39cce07250e84735d76",
    ),
    "9.14": struct(
        archive_url = "https://github.com/google/or-tools/releases/download/v9.14/or-tools_arm64_macOS-15.5_cpp_v9.14.6206.tar.gz",
        archive_sha256 = "7dd3fc35acc74a85f44e39099dcc2caa698d7a99e659e8d8456ce25bafe4a63b",
        strip_prefix = "or-tools_arm64_macOS-15.5_cpp_v9.14.6206",
        cp_model_proto_url = "https://raw.githubusercontent.com/google/or-tools/v9.14/ortools/sat/cp_model.proto",
        cp_model_proto_sha256 = "6f4081e16c00f2ae48affdbca6448e74115a117d8fa70d5cbd968fb81b38f756",
        sat_parameters_proto_url = "https://raw.githubusercontent.com/google/or-tools/v9.14/ortools/sat/sat_parameters.proto",
        sat_parameters_proto_sha256 = "632c8425394710255ae29f82ea5027ae335a916b7c6db39cce07250e84735d76",
    ),
    "9.15": struct(
        archive_url = "https://github.com/google/or-tools/releases/download/v9.15/or-tools_arm64_macOS-26.2_cpp_v9.15.6755.tar.gz",
        archive_sha256 = "de0400a45939a66ee13cd8360c230e830fc5e03a6ed5a8a8b60f58a39e4a67bc",
        strip_prefix = "or-tools_arm64_macOS-26.2_cpp_v9.15.6755",
        cp_model_proto_url = "https://raw.githubusercontent.com/google/or-tools/v9.15/ortools/sat/cp_model.proto",
        cp_model_proto_sha256 = "c967180600fab5db4fc8b7477fef56c3c6d3c0714b1f0355697f96d147f77d96",
        sat_parameters_proto_url = "https://raw.githubusercontent.com/google/or-tools/v9.15/ortools/sat/sat_parameters.proto",
        sat_parameters_proto_sha256 = "9a5e08486a63414191870bd9953f9e561af221e165654913a33662bf1b674308",
    ),
}

_VERSION_ALIASES = {
    "9.11.4210": "9.11",
    "9.12.4544": "9.12",
    "9.13.4784": "9.13",
    "9.14.6206": "9.14",
    "9.15.6755": "9.15",
}

_PREPARE_LIBS_PY = """\
import os
import subprocess
from pathlib import Path

lib_dir = Path("lib")
excluded_prefixes = ("libprotobuf-lite.", "libprotoc.", "libortools_flatzinc.")

soname_dylibs = []
real_dylibs = sorted(
    p for p in lib_dir.iterdir()
    if p.name.endswith(".dylib") and not p.is_symlink()
)

for real_path in real_dylibs:
    if real_path.name.startswith(excluded_prefixes):
        continue
    out = subprocess.check_output(["/usr/bin/otool", "-D", str(real_path)], text=True).strip().splitlines()
    soname = os.path.basename(out[-1].strip())
    if soname.startswith(excluded_prefixes):
        continue
    soname_path = lib_dir / soname
    # Materialize any intra-directory soname symlink as a hardlink to the real
    # Mach-O file so Bazel cc_import stages regular files matching LC_ID_DYLIB
    # without altering Mach-O bytes or invalidating Apple Silicon signatures.
    if soname_path.is_symlink():
        soname_path.unlink()
        os.link(real_path, soname_path)
    soname_dylibs.append(f"lib/{soname}")

static_libs = []
if (lib_dir / "libprotobuf.a").exists():
    # OR-Tools <= 9.11 bundles protobuf & abseil as static .a archives.
    for static_path in sorted(lib_dir.glob("*.a")):
        if not static_path.name.startswith(excluded_prefixes):
            static_libs.append(f"lib/{static_path.name}")

lines = [
    "# Auto-generated by extensions.bzl (_ortools_repo)",
    "ORTOOLS_SONAME_DYLIBS = [",
]
for item in sorted(set(soname_dylibs)):
    lines.append(f'    "{item}",')
lines.append("]")
lines.append("ORTOOLS_STATIC_LIBS = [")
for item in static_libs:
    lines.append(f'    "{item}",')
lines.append("]")
Path("sonames.bzl").write_text("\\n".join(lines) + "\\n")
"""

def _ortools_repo_impl(rctx):
    rctx.report_progress("Downloading and extracting OR-Tools C++ archive")
    rctx.download_and_extract(
        url = rctx.attr.archive_url,
        sha256 = rctx.attr.archive_sha256,
        stripPrefix = rctx.attr.strip_prefix,
    )

    rctx.report_progress("Downloading version-matched CP-SAT .proto files")
    rctx.download(
        url = rctx.attr.cp_model_proto_url,
        sha256 = rctx.attr.cp_model_proto_sha256,
        output = "protos/cp_model.proto",
    )
    rctx.download(
        url = rctx.attr.sat_parameters_proto_url,
        sha256 = rctx.attr.sat_parameters_proto_sha256,
        output = "protos/sat_parameters.proto",
    )

    res = rctx.execute(["/usr/bin/python3", "-c", _PREPARE_LIBS_PY])
    if res.return_code != 0:
        fail("Failed to inspect OR-Tools libraries:\nstdout: {}\nstderr: {}".format(
            res.stdout,
            res.stderr,
        ))

    rctx.file("BUILD.bazel", rctx.read(rctx.attr.build_file))

_ortools_repo = repository_rule(
    implementation = _ortools_repo_impl,
    attrs = {
        "archive_sha256": attr.string(mandatory = True),
        "archive_url": attr.string(mandatory = True),
        "build_file": attr.label(mandatory = True),
        "cp_model_proto_sha256": attr.string(mandatory = True),
        "cp_model_proto_url": attr.string(mandatory = True),
        "sat_parameters_proto_sha256": attr.string(mandatory = True),
        "sat_parameters_proto_url": attr.string(mandatory = True),
        "strip_prefix": attr.string(mandatory = True),
    },
)

_configure_tag = tag_class(
    attrs = {
        "archive_sha256": attr.string(doc = "Optional SHA-256 override for a custom OR-Tools archive URL."),
        "archive_url": attr.string(doc = "Optional custom OR-Tools C++ tar.gz URL."),
        "cp_model_proto_sha256": attr.string(doc = "Optional SHA-256 override for cp_model.proto."),
        "cp_model_proto_url": attr.string(doc = "Optional URL override for cp_model.proto."),
        "sat_parameters_proto_sha256": attr.string(doc = "Optional SHA-256 override for sat_parameters.proto."),
        "sat_parameters_proto_url": attr.string(doc = "Optional URL override for sat_parameters.proto."),
        "strip_prefix": attr.string(doc = "Optional strip_prefix override for a custom OR-Tools archive."),
        "version": attr.string(
            default = _DEFAULT_ORTOOLS_VERSION,
            doc = "OR-Tools release version to download (e.g., '9.15', '9.14', '9.13', '9.12', '9.11').",
        ),
    },
)

def _select_config(mctx):
    # Root module configuration takes precedence over non-root defaults.
    selected = None
    for mod in mctx.modules:
        if mod.is_root and mod.tags.configure:
            selected = mod.tags.configure[-1]
            break
    if selected == None:
        for mod in mctx.modules:
            if mod.tags.configure:
                selected = mod.tags.configure[-1]
                break
    return selected

def _ortools_impl(mctx):
    tag = _select_config(mctx)
    raw_version = tag.version if tag else _DEFAULT_ORTOOLS_VERSION
    norm_version = _VERSION_ALIASES.get(raw_version.removeprefix("v"), raw_version.removeprefix("v"))

    base = _ORTOOLS_RELEASES.get(norm_version)
    if base == None and not (tag and tag.archive_url):
        fail("Unsupported OR-Tools version '{}'. Supported catalog versions: {} (or supply explicit archive_url, archive_sha256, strip_prefix, and proto URLs).".format(
            raw_version,
            ", ".join(sorted(_ORTOOLS_RELEASES.keys())),
        ))

    archive_url = (tag.archive_url if tag and tag.archive_url else base.archive_url)
    archive_sha256 = (tag.archive_sha256 if tag and tag.archive_sha256 else base.archive_sha256)
    strip_prefix = (tag.strip_prefix if tag and tag.strip_prefix else base.strip_prefix)
    cp_model_proto_url = (tag.cp_model_proto_url if tag and tag.cp_model_proto_url else base.cp_model_proto_url)
    cp_model_proto_sha256 = (tag.cp_model_proto_sha256 if tag and tag.cp_model_proto_sha256 else base.cp_model_proto_sha256)
    sat_parameters_proto_url = (tag.sat_parameters_proto_url if tag and tag.sat_parameters_proto_url else base.sat_parameters_proto_url)
    sat_parameters_proto_sha256 = (tag.sat_parameters_proto_sha256 if tag and tag.sat_parameters_proto_sha256 else base.sat_parameters_proto_sha256)

    _ortools_repo(
        name = "ortools-lib",
        archive_url = archive_url,
        archive_sha256 = archive_sha256,
        strip_prefix = strip_prefix,
        cp_model_proto_url = cp_model_proto_url,
        cp_model_proto_sha256 = cp_model_proto_sha256,
        sat_parameters_proto_url = sat_parameters_proto_url,
        sat_parameters_proto_sha256 = sat_parameters_proto_sha256,
        build_file = Label("//ext:ortools.BUILD"),
    )

    return mctx.extension_metadata(reproducible = True)

ortools = module_extension(
    implementation = _ortools_impl,
    tag_classes = {
        "configure": _configure_tag,
    },
)
