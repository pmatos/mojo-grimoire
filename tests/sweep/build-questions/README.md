# Feature: questions about the build

A feature of the rule loop (#1947)
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)):
`is_defined` and its relatives, which read the `-D` flags of the build, and
`CompilationTarget`, which tells for which machine the program is built.

In one sentence: each is an ordinary function whose answer is fixed for one
build, called at compile time or at run time alike.

## Rule

1. **Import.** All names come from `std.sys` (`df_noimp`, `ta_noimp`,
   `ta_width_noimp`), but `platform_map` from `std.sys.info`, and
   `optimization_level`, `debug_level` and `sanitize_address` from
   `std.sys.compile`.
2. **Use.** The answer is a constant wherever the call may run at compile
   time: a `comptime` name, a parameter, a `comptime if`, of which only the
   chosen branch is part of the program (`df_const`, `df_ctif`, `df_int_ty`,
   `ta_ctif`, `ta_bool_expr`).
3. **A constant, not a known one.** The compiler checks the program without
   the answer ([comptime-if](../comptime-if/README.md), point 6). After
   `comptime if CompilationTarget.is_linux(): x = 1` the variable `x` may
   have no value (`ta_known`, `df_ctif_known`, `df_known_const`); a `where`
   with such a claim is never proved, true or not (`ta_where*`); and a
   struct with `(K where CompilationTarget.is_linux())` conforms to `K`
   nowhere (`tr_build_cond` of
   [conditional-conformance](../conditional-conformance/README.md)).
4. **`is_defined["A"]()`** is true when the build has `-D A` or `-D A=v`. The
   name is a constant string (`df_var`, `df_int_name`). The compiler itself
   defines `__OPTIMIZATION_LEVEL` and `__SANITIZE_ADDRESS` (`df_is`).
5. **`get_defined_int`, `_string`, `_bool` and `_dtype`** give the value of
   `-D A=v`, and without `-D A` the default, the second parameter.
   `get_defined_bool` has the default `False`, `get_defined_dtype` none, so
   one must be given (`df_bool`, `df_dtype*`). For the other two a missing
   name without a default is an error when the call is reached
   (`df_int_nodefault*`, `df_str_no`).
6. **`CompilationTarget`** answers with static methods. The reference machine
   gives true for `is_linux` and `is_x86`, and false for `is_macos`, `is_arm`,
   `is_riscv` and every `is_apple_*` (`ta_os`, `ta_cpu`, `ta_apple`). It also
   has no GPU: `is_gpu()` and its relatives are false (`ta_gpu`).
7. **By platform.** `platform_map["what", linux=1, macos=2]()` picks the
   value of the target, and `unsupported_target_error[operation="what"]()`
   is an error. Both fail only where they are reached, with
   `violatedConstraint` (`ta_platmap3`, `ta_unsup*`).
8. **A branch that is not chosen** is checked like any code, before the
   build is asked: an unknown name, a missing import or a type that does not
   fit is an error there too (`as_type_err`, `as_unknown_arg`, `as_noimp`,
   `li_type_err`, `li_noimp`). It is then dropped, and nothing in it is
   looked at again, so the texts given to `inlined_assembly` and
   `llvm_intrinsic` may be anything, even no instruction at all
   (`as_garbage*`, `li_unreached`). The same holds for a function that is
   never called (`as_garbage_uncalled`, `li_uncalled`) and for what follows a
   chosen branch that returns (`as_garbage_after_return`). A run-time `if`
   drops nothing: there the assembly must be valid.
9. **What the processor can do.** `has_avx2()` and its relatives, and
   `_has_feature["bmi2"]()`, answer for the processor that the build is for.
   They are ordinary answers as in points 2 and 3: a missing or misspelt
   feature is `False`, not an error (`cf_unknown_feature`, `cf_arm`), so the
   portable branch runs. A larger feature comes with the smaller ones,
   `avx2` with `avx` (`cf_order`).
10. `size_of`, `align_of` and `bit_width_of` are those of
   [layout](../layout/README.md) (`ta_size`). The number of processors is
   known at run time only (`ta_cores*`). `debug_assert(c)` computes `c` and,
   as built here, does not look at it (`ta_debug_*`;
   [asserts](../asserts/README.md)).

## With `-D`

The suite builds every program without flags, so these answers of the pinned
compiler, seen on 2026-12-23, are not recorded as probes. The value of `-D
A=v` is kept as text, and each function reads it when it is called.

| Function | Reads | Fails, even with a default |
|---|---|---|
| `is_defined` | nothing: true for `-D A` too | |
| `get_defined_string` | the text as it is, `-D A=` as empty and `-D A=a=b` as `a=b` | no value |
| `get_defined_int` | decimal digits, `007` as 7 | no value, empty, `-3`, `+3`, `0x10`, `1_000` |
| `get_defined_bool` | `1`, `true`, `True`, `TRUE`, `on`, `On`, `ON` as `True`, all else as `False` | no value |
| `get_defined_dtype` | `int32`, `DType.int32` | no value, `Int32`, `fp16`, `3` |

Names are compared exactly, and the same name twice is an error of the
command line. Digits past the range of `Int` wrap: `99999999999999999999`
is 7766279631452241919, a likely bug with a draft
([record](../../../docs/conformance/compiler-bugs/issue-1947-define-int-wraps.json)).

## A processor without the feature

A build for a plain x86 processor, `mojo build --target-cpu x86-64`, is as
good a build as one for the machine at hand. On the pinned compiler, on
2026-12-23, the same program then got `False` from `has_sse4`, `has_avx`,
`has_avx2`, `has_avx512f`, `has_fma`, `has_vnni` and `_has_feature` of
`sse4.2`, `bmi2` and `popcnt`, `True` only for `sse2`, and
`simd_width_of[DType.float32]()` was 4, not 16; and it ran its portable
branches. So a model that answers these questions with "no" describes a real
build, and never has to run an instruction that it does not know.

It describes that build, not the machine's own: where the two branches do
not compute the same, as for a hash that uses `crc32q` when it can, the
output differs from that of a build without the flag. Such a program is to be
compared with the output of `--target-cpu x86-64`. No probe here depends on
the processor.

## Left out

What an `inlined_assembly` or `llvm_intrinsic` that is reached does, and the
errors of one that is not valid, are not described.


Which vector instructions the processor has, `simd_width_of` as a number, and
the count of processors depend on the machine that runs the suite, and
`optimization_level` on the level, so only relations between them are
recorded (`ta_width2`, `ta_cores`, `df_opt`).

For the model, a build is a record of the flags and the target, fixed before
the program is checked: without flags, for a plain x86 processor under Linux.

## Errors with no class

A failed instantiation with no reason (point 5) is recorded without a class.
[Reflection](../reflection/README.md#errors-with-no-class) proposes one.

## Probes

`df_*`: flags; `ta_*`: the target; `cf_*`: what the processor can do; `as_*`,
`li_*`: assembly and LLVM intrinsics in a branch that is not chosen.
