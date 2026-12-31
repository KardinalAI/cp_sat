"""BUILD definition for the downloaded prebuilt OR-Tools C++ distribution."""

load("@rules_cc//cc:defs.bzl", "cc_import", "cc_library")
load(":sonames.bzl", "ORTOOLS_SONAME_DYLIBS", "ORTOOLS_STATIC_LIBS")

package(default_visibility = ["//visibility:public"])

exports_files([
    "bin/protoc",
    "protos/cp_model.proto",
    "protos/sat_parameters.proto",
])

# Import each runtime shared library under its exact LC_ID_DYLIB soname so
# Bazel stages every transitive @rpath dependency into _solib_darwin_arm64 and
# test/binary runfiles.
[
    cc_import(
        name = "dylib_" + dylib.removeprefix("lib/").replace(".", "_").replace("-", "_"),
        shared_library = dylib,
    )
    for dylib in ORTOOLS_SONAME_DYLIBS
]

# Import static archives when targeting older OR-Tools releases (e.g. 9.11).
[
    cc_import(
        name = "static_" + archive.removeprefix("lib/").removesuffix(".a").replace(".", "_").replace("-", "_"),
        static_library = archive,
    )
    for archive in ORTOOLS_STATIC_LIBS
]

cc_library(
    name = "ortools",
    hdrs = glob([
        "include/**/*.h",
        "include/**/*.inc",
    ]),
    defines = [
        # Match prebuilt Release OR-Tools ABI in Bazel fastbuild (e.g.
        # `ortools/util/time_limit.h` guards `deterministic_counters_` with `#ifndef NDEBUG`).
        "NDEBUG",
        "OR_PROTO_DLL=",
        "USE_BOP",
        "USE_CBC",
        "USE_CLP",
        "USE_GLOP",
        "USE_HIGHS",
        "USE_MATH_OPT",
        "USE_PDLP",
        "USE_SCIP",
    ],
    includes = ["include"],
    deps = [
        ":dylib_" + dylib.removeprefix("lib/").replace(".", "_").replace("-", "_")
        for dylib in ORTOOLS_SONAME_DYLIBS
    ] + [
        ":static_" + archive.removeprefix("lib/").removesuffix(".a").replace(".", "_").replace("-", "_")
        for archive in ORTOOLS_STATIC_LIBS
    ],
)

# Bundled protoc executable + its @loader_path/../lib shared libraries for
# hermetic Rust prost code generation without compiling protobuf from source.
filegroup(
    name = "protoc_files",
    srcs = ["bin/protoc"] + glob(["lib/*.dylib"]),
)

filegroup(
    name = "sat_protos",
    srcs = [
        "protos/cp_model.proto",
        "protos/sat_parameters.proto",
    ],
)
