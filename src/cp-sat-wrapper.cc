#include "cp_sat/src/cp-sat-wrapper.h"
#include "cp_sat/src/ffi.rs.h"

#include <atomic>
#include <cstddef>
#include <cstdint>
#include <exception>
#include <limits>
#include <mutex>
#include <optional>
#include <stdexcept>
#include <string>
#include <vector>

#include "ortools/sat/cp_model.h"
#include "ortools/sat/cp_model.pb.h"
#include "ortools/sat/cp_model_checker.h"
#include "ortools/sat/cp_model_solver.h"
#include "ortools/sat/sat_parameters.pb.h"
#include "ortools/util/time_limit.h"

namespace cp_sat_ffi {
namespace {

namespace sat = ::operations_research::sat;
using ::operations_research::TimeLimit;

// Deserializes a protobuf message from a borrowed Rust byte slice.
//
// Unlike `assert()`, these checks remain active in `-DNDEBUG` release builds:
// 1. Guards against `size_t -> int` narrowing overflow (Protobuf's `ParseFromArray`
//    takes a 32-bit signed `int`).
// 2. Throws `std::invalid_argument` on malformed payloads, which `cxx` catches at
//    the FFI boundary and converts into `Err(cxx::Exception)` on the Rust side.
template <typename Proto>
Proto parse_proto(rust::Slice<const std::uint8_t> buf, const char* name) {
    if (buf.size() > static_cast<std::size_t>(std::numeric_limits<int>::max())) {
        throw std::overflow_error(
            std::string(name) + " buffer exceeds protobuf INT_MAX byte limit");
    }
    Proto proto;
    if (!proto.ParseFromArray(buf.data(), static_cast<int>(buf.size()))) {
        throw std::invalid_argument(
            std::string("Failed to parse ") + name + " protobuf payload");
    }
    return proto;
}

// Serializes a protobuf message directly into a Rust-owned `Vec<uint8_t>`.
//
// Allocating via the `resize_byte_vec` Rust callback ensures the returned buffer
// lives on Rust's allocator from the start—avoiding cross-runtime `malloc`/`free`
// mismatches, memory leaks on decode failures, and null-pointer slice hazards when
// `byte_size == 0`.
template <typename Proto>
rust::Vec<std::uint8_t> serialize_proto(const Proto& proto, const char* name) {
    const std::size_t byte_size = proto.ByteSizeLong();
    if (byte_size > static_cast<std::size_t>(std::numeric_limits<int>::max())) {
        throw std::overflow_error(
            std::string(name) + " serialized size exceeds protobuf INT_MAX byte limit");
    }
    rust::Vec<std::uint8_t> out;
    if (byte_size == 0) {
        return out;
    }
    resize_byte_vec(out, byte_size);
    if (!proto.SerializeToArray(out.data(), static_cast<int>(byte_size))) {
        throw std::runtime_error(
            std::string("Failed to serialize ") + name + " protobuf payload");
    }
    return out;
}

}  // namespace

rust::Vec<std::uint8_t> cp_sat_solve(rust::Slice<const std::uint8_t> model_buf) {
    const sat::CpModelProto model = parse_proto<sat::CpModelProto>(model_buf, "CpModelProto");
    const sat::CpSolverResponse response = sat::Solve(model);
    return serialize_proto(response, "CpSolverResponse");
}

rust::Vec<std::uint8_t> cp_sat_solve_with_parameters(
    rust::Slice<const std::uint8_t> model_buf,
    rust::Slice<const std::uint8_t> params_buf) {
    const sat::CpModelProto model = parse_proto<sat::CpModelProto>(model_buf, "CpModelProto");
    const sat::SatParameters params = parse_proto<sat::SatParameters>(params_buf, "SatParameters");
    const sat::CpSolverResponse response = sat::SolveWithParameters(model, params);
    return serialize_proto(response, "CpSolverResponse");
}

rust::Vec<std::uint8_t> cp_sat_solve_with_parameters_and_observer(
    rust::Slice<const std::uint8_t> model_buf,
    bool has_params,
    rust::Slice<const std::uint8_t> params_buf,
    const ObserverContext& observer) {
    const sat::CpModelProto model_proto =
        parse_proto<sat::CpModelProto>(model_buf, "CpModelProto");
    const std::optional<sat::SatParameters> params = has_params
        ? std::optional<sat::SatParameters>(
              parse_proto<sat::SatParameters>(params_buf, "SatParameters"))
        : std::nullopt;

    // Declared BEFORE `sat::Model model` so C++ reverse destruction runs
    // `~Model()` while these objects referenced by `TimeLimit` and the
    // observer lambda are still alive.
    std::atomic<bool> stopped(false);
    // Protects `scratch_buf`, `callback_exception`, and serializes observer calls
    // across concurrent OR-Tools portfolio/LNS worker threads.
    std::mutex observer_mutex;
    // Reused across all intermediate solutions to avoid per-solution heap churn.
    std::vector<std::uint8_t> scratch_buf;
    std::exception_ptr callback_exception = nullptr;

    sat::Model model;
    if (params.has_value()) {
        model.Add(sat::NewSatParameters(*params));
    }
    // External atomic stop flag polled cooperatively by all OR-Tools search workers.
    model.GetOrCreate<TimeLimit>()->RegisterExternalBooleanAsLimit(&stopped);

    model.Add(sat::NewFeasibleSolutionObserver([&](const sat::CpSolverResponse& r) {
        std::lock_guard<std::mutex> lock(observer_mutex);
        // Once stopped (by user returning `false`, a Rust panic, or a C++ error),
        // ignore any in-flight solutions queued from sibling worker threads.
        if (stopped.load(std::memory_order_acquire)) {
            return;
        }
        try {
            const std::size_t byte_size = r.ByteSizeLong();
            if (byte_size > static_cast<std::size_t>(std::numeric_limits<int>::max())) {
                throw std::overflow_error(
                    "CpSolverResponse serialized size exceeds protobuf INT_MAX byte limit");
            }
            scratch_buf.resize(byte_size);
            if (byte_size > 0 &&
                !r.SerializeToArray(scratch_buf.data(), static_cast<int>(byte_size))) {
                throw std::runtime_error(
                    "Failed to serialize intermediate CpSolverResponse protobuf payload");
            }

            // Rust slices (`&[u8]`) require a non-null, aligned pointer even when
            // `len == 0`, whereas `std::vector::data()` on an empty vector may be `nullptr`.
            static constexpr std::uint8_t kEmptyByte = 0;
            const std::uint8_t* ptr = byte_size > 0 ? scratch_buf.data() : &kEmptyByte;
            const rust::Slice<const std::uint8_t> slice(ptr, byte_size);

            // Sticky transition to `true`: never overwrite `stopped` back to `false`.
            if (!observer.on_solution(slice)) {
                stopped.store(true, std::memory_order_release);
            }
        } catch (...) {
            // Never allow a C++ exception to unwind into OR-Tools worker threads
            // (which may be compiled with `-fno-exceptions`); capture it, request a
            // clean solver stop, and rethrow on the calling thread below.
            callback_exception = std::current_exception();
            stopped.store(true, std::memory_order_release);
        }
    }));

    const sat::CpSolverResponse response = sat::SolveCpModel(model_proto, &model);
    if (callback_exception) {
        std::rethrow_exception(callback_exception);
    }
    return serialize_proto(response, "CpSolverResponse");
}

rust::String cp_sat_model_stats(rust::Slice<const std::uint8_t> model_buf) {
    const sat::CpModelProto model = parse_proto<sat::CpModelProto>(model_buf, "CpModelProto");
    const std::string err = sat::ValidateCpModel(model);
    if (!err.empty()) {
        return rust::String::lossy("Invalid model: " + err);
    }
    const std::string stats = sat::CpModelStats(model);
    // Use lossy UTF-8 conversion so arbitrary bytes in diagnostic output never throw.
    return rust::String::lossy(stats);
}

rust::String cp_sat_solver_response_stats(
    rust::Slice<const std::uint8_t> response_buf,
    bool has_objective) {
    const sat::CpSolverResponse response =
        parse_proto<sat::CpSolverResponse>(response_buf, "CpSolverResponse");
    const std::string stats = sat::CpSolverResponseStats(response, has_objective);
    return rust::String::lossy(stats);
}

rust::String cp_sat_validate_model(rust::Slice<const std::uint8_t> model_buf) {
    const sat::CpModelProto model = parse_proto<sat::CpModelProto>(model_buf, "CpModelProto");
    const std::string validation = sat::ValidateCpModel(model);
    return rust::String::lossy(validation);
}

bool cp_sat_solution_is_feasible(
    rust::Slice<const std::uint8_t> model_buf,
    rust::Slice<const std::int64_t> solution_buf) {
    const sat::CpModelProto model = parse_proto<sat::CpModelProto>(model_buf, "CpModelProto");
    if (solution_buf.size() != static_cast<std::size_t>(model.variables_size()) ||
        !sat::ValidateCpModel(model).empty()) {
        return false;
    }
    const std::vector<std::int64_t> variable_values(solution_buf.begin(), solution_buf.end());
    return sat::SolutionIsFeasible(model, variable_values);
}

}  // namespace cp_sat_ffi
