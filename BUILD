load("@crate_index//:defs.bzl", "all_crate_deps")
load("@rules_cc//cc:defs.bzl", "cc_library")
load("@rules_rust//cargo:defs.bzl", "cargo_build_script")
load("@rules_rust//rust:defs.bzl", "rust_binary", "rust_doc_test", "rust_library", "rust_test")
load("//ext:rust_cxx_bridge.bzl", "rust_cxx_bridge")

package(
    default_visibility = ["//:__subpackages__"],
)

# Runs prost_build hermetically using the bundled protoc and version-matched
# .proto definitions from @ortools-lib while skipping C++ compilation.
cargo_build_script(
    name = "proto_build_script",
    srcs = glob(["build_script/**/*.rs"]),
    build_script_env = {
        "BAZEL_SKIP_CPP": "1",
        "ORTOOLS_CP_MODEL_PROTO": "$(execpath @ortools-lib//:protos/cp_model.proto)",
        "ORTOOLS_SAT_PARAMETERS_PROTO": "$(execpath @ortools-lib//:protos/sat_parameters.proto)",
        "PROTOC": "$(execpath @ortools-lib//:bin/protoc)",
    },
    crate_root = "build_script/main.rs",
    data = [
        "@ortools-lib//:bin/protoc",
        "@ortools-lib//:protoc_files",
        "@ortools-lib//:protos/cp_model.proto",
        "@ortools-lib//:protos/sat_parameters.proto",
    ],
    edition = "2021",
    pkg_name = "cp_sat",
    deps = all_crate_deps(
        build = True,
    ),
)

# Exposes `#include "cp_sat/src/cp-sat-wrapper.h"` to both the generated cxx
# bridge and the handwritten C++ wrapper.
cc_library(
    name = "cp_sat_wrapper_hdrs",
    hdrs = ["src/cp-sat-wrapper.h"],
    include_prefix = "cp_sat",
    deps = ["@crate_index//:cxx_cc"],
)

# Generates and compiles `cp_sat/src/ffi.rs.h` and `src/ffi.rs.cc` from `#[cxx::bridge]`.
rust_cxx_bridge(
    name = "ffi_bridge",
    src = "src/ffi.rs",
    copts = ["-std=c++20"],
    include_prefix = "cp_sat",
    deps = [
        ":cp_sat_wrapper_hdrs",
        "@crate_index//:cxx_cc",
    ],
)

# Compiles `src/cp-sat-wrapper.cc` against OR-Tools C++ headers and links its
# shared/static libraries with proper macOS @rpath / runfiles propagation.
cc_library(
    name = "cp_sat_wrapper_cc",
    srcs = ["src/cp-sat-wrapper.cc"],
    copts = ["-std=c++20"],
    deps = [
        ":cp_sat_wrapper_hdrs",
        ":ffi_bridge",
        "@crate_index//:cxx_cc",
        "@ortools-lib//:ortools",
    ],
)

rust_library(
    name = "cp_sat",
    srcs = glob(
        include = ["src/**/*.rs"],
        exclude = ["src/main.rs"],
    ),
    crate_name = "cp_sat",
    edition = "2021",
    link_deps = [
        ":cp_sat_wrapper_cc",
    ],
    proc_macro_deps = all_crate_deps(
        proc_macro = True,
    ),
    visibility = ["//visibility:public"],
    deps = all_crate_deps(
        normal = True,
    ) + [
        ":proto_build_script",
    ],
)

# Backwards-compatible target alias for existing references.
alias(
    name = "cp_sat_wrapper_lib",
    actual = ":cp_sat",
    visibility = ["//visibility:public"],
)

rust_binary(
    name = "cp_sat_wrapper",
    srcs = ["src/main.rs"],
    edition = "2021",
    proc_macro_deps = all_crate_deps(
        proc_macro = True,
    ),
    visibility = ["//visibility:public"],
    deps = all_crate_deps(
        normal = True,
    ) + [
        ":cp_sat",
    ],
)

rust_test(
    name = "cp_sat_unit_test",
    size = "small",
    crate = ":cp_sat",
)

# Note: rules_rust's rust_doc_test omits CcInfo dynamic_library flags (-l...) and
# strips trailing-slash bin roots while leaving `-Lnative=bazel-out/.../bin`.
# We pass the staged runfiles library search path and rpath explicitly here.
rust_doc_test(
    name = "cp_sat_doc_test",
    size = "medium",
    crate = ":cp_sat",
    rustdoc_flags = [
        "-Lnative=.",
        "-Lnative=${pwd}/external/+ortools+ortools-lib/lib",
        "-Clink-arg=-lortools",
        "-Clink-arg=-lprotobuf",
        "-Clink-arg=-labsl_raw_hash_set",
        "-Clink-arg=-labsl_raw_logging_internal",
        "-Clink-arg=-Wl,-rpath,${pwd}/external/+ortools+ortools-lib/lib",
    ],
)

[
    rust_test(
        name = test_name,
        size = "small",
        srcs = ["tests/" + test_name + ".rs"],
        edition = "2021",
        proc_macro_deps = all_crate_deps(
            proc_macro = True,
            proc_macro_dev = True,
        ),
        deps = all_crate_deps(
            normal = True,
            normal_dev = True,
        ) + [
            ":cp_sat",
        ],
    )
    for test_name in [
        "assumptions_and_enforcement",
        "bool_cst",
        "ffi_safety",
        "sat_parameters",
        "tutorial_tests",
    ]
]
