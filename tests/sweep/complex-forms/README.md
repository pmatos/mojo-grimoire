# Feature: complex numbers, forms

More probes of complex numbers (#2507). The rule is in
[complex](../complex/README.md); this folder holds the probes of the round that
tried to break it, each written with the result that the rule predicted.

- `making`: what an initializer takes, and what tells the type when the brackets
  leave something out
- `operators`: `{…}` and `[…]` beside an operator, misfits, and methods called by
  name
- `values`: numbers of bools, infinities and NaN, and printing
- `programs`: functions with parameters, containers, types of the program, and
  small programs
- `compile_time`: constants, parameters and the limits of a square root
- `errors`: which of two errors comes first
- `names`: imports
- `review`: what the review of the model found: `*=` on an element with several indices
  (`sub_*`), names that only the library has (`name_*`), braces for `fill` (`fill_*`), and
  function types that name a complex number (`fn_*`)
- `constants_times_numbers`: a constant times a plain number in code that runs. The rule is that of any
  constant whose type has several overloads of a method (`comptime/mo_*`)
- `read_only_elements`: a change of a complex number that a getter gives and no setter stores (`nc_*`)
- `random`: 25 generated programs over fourteen types of parts, with 1, 2 and 4
  lanes, whose 270 lines were predicted in exact arithmetic. `random_4` holds the
  two of 270 generated programs that put complex numbers into functions, structs,
  containers and constants on which the model was wrong at first

## Rejections without a class

These messages match no pattern of `tests/conformance/diagnostics.json`, so their
probes record no class.

| Message | Probes |
| --- | --- |
| `SIMD vector length must be a power of two`, as for a vector ([simd](../simd/README.md)) | `t_len3`, `t_len0`, `j_k_len3` |
| `call intrinsic signature i32 (i32) to overloaded intrinsic "llvm.sqrt"`, for `norm` of integers | `m_int_norm*`, `m_int_abs`, `g_int_norm_generic` |
| `failed to produce an archive for the module`, for an 8-bit float part that is compared with 0 | `t_f8_print` |
| `package 'complex' does not contain 'Complex'` | `i_missing*`, `h_i_missing_then_type`, `name_import` |
| `package 'complex' has no declaration 'Complex'`, after `import` | `h_i_module_missing` |
| `import of 'abs' is ambiguous` | `j_i_math_abs_*` |
| `LLVM Translation failed for operation: builtin.unrealized_conversion_cast` | `r_k_norm_same` |
| `unable to locate module 'complex'` | `i_short` |

## Compiler bugs

The human ruled on each of these on 2026-12-30, in the comments of #2507. A departure
of the model needs its entry in the decision log first.

- **Equal lanes.** At compile time, an intrinsic of LLVM whose result has equal lanes gives
  one number in place of the vector, and the build fails (`r_k_norm_same`). The model gives
  the result of a run, so the probe is in `behind.json` (#2501)
  ([constant-lanes](../../../docs/conformance/compiler-bugs/issue-2507-constant-lanes.json)).
- **A square root that is not finite.** At compile time that of an infinite, NaN or negative
  number fails (`r_k_norm_nan`, `l_k_over_norm`). The fixed compiler gives the result of a run. The
  model still does what the compiler does, until the decision log has the entry
  ([constant-sqrt](../../../docs/conformance/compiler-bugs/issue-2507-constant-sqrt.json)).
- **`norm` of integers** fails with an error inside the library. The fix is a proper rejection, which
  the model has
  ([int-norm](../../../docs/conformance/compiler-bugs/issue-2507-int-norm.json)).
- **Overflow** of `abs` and `/`, which point 4 of the rule describes. Others reported it, and
  Modular accepted both reports. The model follows the compiler until Modular merges a fix and
  the pin moves; the proposed fixes change the last digit of many results
  ([overflow](../../../docs/conformance/compiler-bugs/issue-2507-overflow.json)).
