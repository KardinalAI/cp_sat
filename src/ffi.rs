use crate::proto;
use prost::Message;
use std::any::Any;
use std::panic::{self, AssertUnwindSafe};
use std::sync::Mutex;

// `cxx` generates both the Rust `extern "C"` shims and the `cp_sat/src/ffi.rs.h`
// C++ header included by `src/cp-sat-wrapper.cc`, guaranteeing at compile time
// that Rust and C++ function signatures and data layouts cannot drift out of sync.
//
// Any C++ function declared here as returning `Result<T>` is automatically wrapped
// in a C++ `try / catch (const std::exception&)` block by `cxx` and surfaced in
// Rust as `Result<T, cxx::Exception>`.
#[allow(unsafe_code)]
#[cxx::bridge(namespace = "cp_sat_ffi")]
mod bridge {
    extern "Rust" {
        // Opaque handle wrapping the user's solution observer closure so C++ never
        // manipulates raw `void*` pointers or untyped function trampolines.
        type ObserverContext<'a>;

        // Exposed to C++ because `rust::Vec<uint8_t>` in C++ intentionally omits
        // `.resize()`. Resizing on the Rust side allocates directly on Rust's global
        // allocator (using zeroed allocation for fresh vectors) so C++ can serialize
        // protobuf bytes straight into `buf.data()` without cross-runtime `malloc`/`free`.
        fn resize_byte_vec(buf: &mut Vec<u8>, len: usize);

        // Invoked by the C++ `NewFeasibleSolutionObserver` callback with a borrowed
        // slice of serialized `CpSolverResponse` bytes. Returns `true` to continue
        // searching or `false` to halt the solver.
        fn on_solution(&self, response_bytes: &[u8]) -> bool;
    }

    unsafe extern "C++" {
        include!("cp_sat/src/cp-sat-wrapper.h");

        fn cp_sat_solve(model_buf: &[u8]) -> Result<Vec<u8>>;
        fn cp_sat_solve_with_parameters(
            model_buf: &[u8],
            params_buf: &[u8],
        ) -> Result<Vec<u8>>;
        fn cp_sat_solve_with_parameters_and_observer(
            model_buf: &[u8],
            has_params: bool,
            params_buf: &[u8],
            observer: &ObserverContext<'_>,
        ) -> Result<Vec<u8>>;
        fn cp_sat_model_stats(model_buf: &[u8]) -> Result<String>;
        fn cp_sat_solver_response_stats(
            response_buf: &[u8],
            has_objective: bool,
        ) -> Result<String>;
        fn cp_sat_validate_model(model_buf: &[u8]) -> Result<String>;
        fn cp_sat_solution_is_feasible(
            model_buf: &[u8],
            solution_buf: &[i64],
        ) -> Result<bool>;
    }
}

/// Helper called from C++ to resize a Rust-owned `Vec<u8>` prior to `SerializeToArray`.
fn resize_byte_vec(buf: &mut Vec<u8>, len: usize) {
    buf.resize(len, 0);
}

/// Decodes a serialized [`proto::CpSolverResponse`] returned by the C++ wrapper.
fn decode_response(bytes: &[u8]) -> proto::CpSolverResponse {
    proto::CpSolverResponse::decode(bytes)
        .expect("Failed to decode CpSolverResponse protobuf returned by OR-Tools")
}

/// Mutable state protected by [`ObserverContext`]'s mutex.
struct ObserverState<'a> {
    /// Borrowed user callback; `+ Send` ensures captured state can safely be
    /// accessed from OR-Tools background worker threads (`num_search_workers > 1`).
    callback: &'a mut (dyn FnMut(proto::CpSolverResponse) -> bool + Send + 'a),
    /// Stores any panic payload caught during [`ObserverContext::on_solution`] so
    /// unwinding never crosses into C++ stack frames.
    panic_payload: Option<Box<dyn Any + Send + 'static>>,
}

/// Thread-safe, panic-catching FFI wrapper around a user solution observer closure.
struct ObserverContext<'a> {
    state: Mutex<ObserverState<'a>>,
}

// Zero-cost compile-time assertion enforcing key FFI and concurrency invariants:
// - `Sized + Unpin` are required by `cxx` for opaque `extern "Rust"` types.
// - `Send + Sync` are NOT enforced automatically by `cxx` when passing `&ObserverContext`,
//   yet OR-Tools shares `const ObserverContext&` across multiple C++ solver worker threads.
//   If a future refactor ever makes `ObserverContext` `!Send` or `!Sync` (e.g. swapping
//   `Mutex` for `RefCell` or dropping `+ Send`), compilation will fail here immediately.
const _: () = {
    fn assert_observer_bounds<T: Sized + Unpin + Send + Sync>() {}
    fn check<'a>(_: Option<&'a ()>) {
        assert_observer_bounds::<ObserverContext<'a>>();
    }
    let _ = check;
};

impl<'a> ObserverContext<'a> {
    fn new(callback: &'a mut (dyn FnMut(proto::CpSolverResponse) -> bool + Send + 'a)) -> Self {
        Self {
            state: Mutex::new(ObserverState {
                callback,
                panic_payload: None,
            }),
        }
    }

    /// Entry point called from C++ whenever OR-Tools finds a new feasible solution.
    ///
    /// `cxx` marks `extern "Rust"` methods `noexcept` on the C++ side, so letting a
    /// Rust panic escape this function would trigger `std::terminate()` (or UB across
    /// C++ worker threads). We therefore catch any panic, stash its payload, and
    /// return `false` to ask OR-Tools to stop and join all worker threads cleanly.
    fn on_solution(&self, response_bytes: &[u8]) -> bool {
        let mut guard = match self.state.lock() {
            Ok(guard) => guard,
            Err(poisoned) => poisoned.into_inner(),
        };
        if guard.panic_payload.is_some() {
            return false;
        }

        let response = match proto::CpSolverResponse::decode(response_bytes) {
            Ok(resp) => resp,
            Err(err) => {
                // Guard against a custom `log::Log` panicking across `extern "Rust"`.
                if let Err(payload) = panic::catch_unwind(AssertUnwindSafe(|| {
                    log::error!("Encountered error when decoding proto message: {err}");
                })) {
                    guard.panic_payload = Some(payload);
                }
                return false;
            }
        };

        let callback = &mut *guard.callback;
        match panic::catch_unwind(AssertUnwindSafe(|| callback(response))) {
            Ok(should_continue) => should_continue,
            Err(payload) => {
                guard.panic_payload = Some(payload);
                false
            }
        }
    }

    /// Consumes the context once `SolveCpModel` has returned and all C++ worker
    /// threads have joined, re-raising any stashed observer panic on the calling
    /// Rust thread.
    fn resume_if_panicked(self) {
        let state = match self.state.into_inner() {
            Ok(state) => state,
            Err(poisoned) => poisoned.into_inner(),
        };
        if let Some(payload) = state.panic_payload {
            panic::resume_unwind(payload);
        }
    }
}

/// Solves the given [CpModelProto][crate::proto::CpModelProto] and
/// returns an instance of
/// [CpSolverResponse][crate::proto::CpSolverResponse].
pub fn solve(model: &proto::CpModelProto) -> proto::CpSolverResponse {
    let model_buf = model.encode_to_vec();
    let response_buf = bridge::cp_sat_solve(&model_buf).expect("CP-SAT solve failed");
    decode_response(&response_buf)
}

/// Solves the given [CpModelProto][crate::proto::CpModelProto] registering the given `observer`
/// to the solver that will be called for every feasible solution.
///
/// The `observer` is a callback that will be called on every feasible solution and should return
/// a [bool] to tell whether or not the solver should continue searching. If `observer` panics,
/// the search is cleanly stopped across all solver threads before resuming the panic on the
/// calling Rust thread.
///
/// Returns an instance of [CpSolverResponse][crate::proto::CpSolverResponse].
pub fn solve_with_parameters_and_observer<F>(
    model: &proto::CpModelProto,
    mut observer: F,
    params: Option<&proto::SatParameters>,
) -> proto::CpSolverResponse
where
    F: FnMut(proto::CpSolverResponse) -> bool + Send,
{
    let model_buf = model.encode_to_vec();
    let params_buf = params.map(Message::encode_to_vec);
    let observer_ctx = ObserverContext::new(&mut observer);

    // Pass an explicit `has_params` flag so `Some(&SatParameters::default())`
    // (which encodes to 0 bytes) remains distinguishable from `None`.
    let result = bridge::cp_sat_solve_with_parameters_and_observer(
        &model_buf,
        params_buf.is_some(),
        params_buf.as_deref().unwrap_or(&[]),
        &observer_ctx,
    );

    // Propagate any panic raised inside `observer` before checking the C++ result.
    observer_ctx.resume_if_panicked();

    let response_buf =
        result.expect("CP-SAT solve_with_parameters_and_observer failed");
    decode_response(&response_buf)
}

/// Solves the given [CpModelProto][crate::proto::CpModelProto] with
/// the given parameters.
pub fn solve_with_parameters(
    model: &proto::CpModelProto,
    params: &proto::SatParameters,
) -> proto::CpSolverResponse {
    let model_buf = model.encode_to_vec();
    let params_buf = params.encode_to_vec();
    let response_buf = bridge::cp_sat_solve_with_parameters(&model_buf, &params_buf)
        .expect("CP-SAT solve_with_parameters failed");
    decode_response(&response_buf)
}

/// Returns a string with some statistics on the given
/// [CpModelProto][crate::proto::CpModelProto].
///
/// If the model fails validation, returns a string prefixed with
/// `"Invalid model: "` instead of calling into OR-Tools' stats formatter.
pub fn cp_model_stats(model: &proto::CpModelProto) -> String {
    let model_buf = model.encode_to_vec();
    bridge::cp_sat_model_stats(&model_buf).expect("CP-SAT cp_model_stats failed")
}

/// Returns a string with some statistics on the solver response.
///
/// If the second argument is false, we will just display NA for the
/// objective value instead of zero. It is not really needed but it
/// makes things a bit clearer to see that there is no objective.
pub fn cp_solver_response_stats(response: &proto::CpSolverResponse, has_objective: bool) -> String {
    let response_buf = response.encode_to_vec();
    bridge::cp_sat_solver_response_stats(&response_buf, has_objective)
        .expect("CP-SAT cp_solver_response_stats failed")
}

/// Verifies that the given model satisfies all the properties
/// described in the proto comments. Returns an empty string if it is
/// the case, otherwise fails at the first error and returns a
/// human-readable description of the issue.
pub fn validate_cp_model(model: &proto::CpModelProto) -> String {
    let model_buf = model.encode_to_vec();
    bridge::cp_sat_validate_model(&model_buf).expect("CP-SAT validate_cp_model failed")
}

/// Verifies that the given variable assignment is a feasible solution
/// of the given model. The values vector should be in one to one
/// correspondence with the model.variables() list of variables.
///
/// Returns `false` if `model` fails validation or if `solution.len()` does not
/// match `model.variables.len()`.
///
/// # Example
///
/// ```
/// # use cp_sat::builder::CpModelBuilder;
/// # use cp_sat::proto::CpSolverStatus;
/// # use cp_sat::ffi::solution_is_feasible;
/// let mut model = CpModelBuilder::default();
/// let x = model.new_bool_var();
/// let y = model.new_bool_var();
/// model.add_and([x, y]);
/// assert!(solution_is_feasible(model.proto(), &[1, 1]));
/// assert!(!solution_is_feasible(model.proto(), &[1, 0]));
/// assert!(!solution_is_feasible(model.proto(), &[0, 1]));
/// assert!(!solution_is_feasible(model.proto(), &[0, 0]));
/// ```
pub fn solution_is_feasible(model: &proto::CpModelProto, solution: &[i64]) -> bool {
    let model_buf = model.encode_to_vec();
    bridge::cp_sat_solution_is_feasible(&model_buf, solution)
        .expect("CP-SAT solution_is_feasible failed")
}
