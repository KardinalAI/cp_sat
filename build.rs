use std::path::PathBuf;

fn main() {
    println!("cargo:rerun-if-changed=src/ffi.rs");
    println!("cargo:rerun-if-changed=src/cp-sat-wrapper.h");
    println!("cargo:rerun-if-changed=src/cp-sat-wrapper.cc");
    println!("cargo:rerun-if-env-changed=BAZEL_SKIP_CPP");
    println!("cargo:rerun-if-env-changed=ORTOOLS_CP_MODEL_PROTO");
    println!("cargo:rerun-if-env-changed=ORTOOLS_PREFIX");
    println!("cargo:rerun-if-env-changed=ORTOOLS_SAT_PARAMETERS_PROTO");
    println!("cargo:rerun-if-env-changed=PROTOC");

    let (cp_model_proto, sat_parameters_proto, proto_include_dir) = match (
        std::env::var("ORTOOLS_CP_MODEL_PROTO"),
        std::env::var("ORTOOLS_SAT_PARAMETERS_PROTO"),
    ) {
        (Ok(cp), Ok(sp)) => {
            let cp_path = PathBuf::from(cp);
            let sp_path = PathBuf::from(sp);
            let include_dir = cp_path
                .parent()
                .expect("ORTOOLS_CP_MODEL_PROTO must have a parent directory")
                .to_path_buf();
            (cp_path, sp_path, include_dir)
        }
        _ => (
            PathBuf::from("src/cp_model.proto"),
            PathBuf::from("src/sat_parameters.proto"),
            PathBuf::from("src"),
        ),
    };

    println!("cargo:rerun-if-changed={}", cp_model_proto.display());
    println!("cargo:rerun-if-changed={}", sat_parameters_proto.display());

    prost_build::compile_protos(&[&cp_model_proto, &sat_parameters_proto], &[&proto_include_dir])
        .expect("Failed to compile CP-SAT .proto definitions");

    if std::env::var("DOCS_RS").is_err() && std::env::var("BAZEL_SKIP_CPP").is_err() {
        let ortools_prefix =
            std::env::var("ORTOOLS_PREFIX").unwrap_or_else(|_| "/opt/ortools".into());
        let ortools_lib_dir = PathBuf::from(&ortools_prefix).join("lib");

        cxx_build::bridge("src/ffi.rs")
            .cpp(true)
            .std("c++20")
            .define("OR_PROTO_DLL", "")
            .file("src/cp-sat-wrapper.cc")
            .include(format!("{ortools_prefix}/include"))
            .compile("cp_sat_wrapper");

        // OR-Tools <= 9.11 bundles static libprotobuf.a; 9.12+ ships separated dylibs.
        if ortools_lib_dir.join("libprotobuf.a").exists() {
            println!("cargo:rustc-link-lib=static=protobuf");
        } else {
            println!("cargo:rustc-link-lib=dylib=protobuf");
            for absl_lib in ["absl_raw_hash_set", "absl_raw_logging_internal"] {
                if ortools_lib_dir.join(format!("lib{absl_lib}.dylib")).exists()
                    || ortools_lib_dir.join(format!("lib{absl_lib}.so")).exists()
                {
                    println!("cargo:rustc-link-lib=dylib={absl_lib}");
                }
            }
        }
        println!("cargo:rustc-link-lib=dylib=ortools");
        println!("cargo:rustc-link-search=native={}", ortools_lib_dir.display());
        println!("cargo:rustc-link-arg=-Wl,-rpath,{}", ortools_lib_dir.display());
    }
}
