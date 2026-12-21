"""Starlark macro to compile a Rust #[cxx::bridge] module into a Bazel cc_library."""

load("@bazel_skylib//rules:run_binary.bzl", "run_binary")
load("@rules_cc//cc:defs.bzl", "cc_library")

def rust_cxx_bridge(name, src, deps = [], copts = [], include_prefix = None, visibility = None):
    """Generates C++ header/source bindings from a #[cxx::bridge] Rust file.

    Args:
        name: Name of the resulting cc_library target.
        src: Rust source file containing #[cxx::bridge] (e.g. "src/ffi.rs").
        deps: C++ dependencies required to compile the generated bridge code.
        copts: C++ compiler flags (e.g. ["-std=c++20"]).
        include_prefix: Optional virtual include prefix (e.g. "cp_sat").
        visibility: Target visibility.
    """
    out_h = src + ".h"
    out_cc = src + ".cc"

    run_binary(
        name = name + "_codegen",
        srcs = [src],
        outs = [out_h, out_cc],
        args = [
            "$(location " + src + ")",
            "-o",
            "$(location " + out_h + ")",
            "-o",
            "$(location " + out_cc + ")",
        ],
        tool = "@cxxbridge_crates//:cxxbridge-cmd__cxxbridge",
        visibility = ["//visibility:private"],
    )

    cc_library(
        name = name,
        srcs = [out_cc],
        hdrs = [out_h],
        copts = copts,
        include_prefix = include_prefix,
        visibility = visibility,
        deps = deps,
    )
