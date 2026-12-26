# Feature: questions about the build

A feature of the rule loop (#1947)
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)):
`is_defined` and its relatives, which read the `-D` flags of the build, and
`CompilationTarget`, which tells for which machine the program is built.

In one sentence: each is an ordinary function whose answer is fixed for one
build, called at compile time or at run time alike.

## Rule

1. **Import.** All names come from `std.sys` (`df_noimp`, `ta_noimp`,
   `ta_width_noimp`), but `platform_map`, `is_64bit` and `is_32bit` only from
   `std.sys.info` (`i_64`), and
   `optimization_level`, `debug_level` and `sanitize_address` from
   `std.sys.compile`. The modules `std.sys.info`, `defines`, `intrinsics` and
   `_assembly` have those they declare (`ta_inner_modules`,
   `as_private_path`). An imported name may not be declared again
   (`ta_shadow_fun`), but a variable may take it (`ta_shadow_var`), and
   without the import it is free (`ta_own_name`).
2. **Use.** The answer is a constant wherever the call may run at compile
   time: a `comptime` name, a parameter, a `comptime if`, of which only the
   chosen branch is part of the program (`df_const`, `df_ctif`, `df_int_ty`,
   `ta_ctif`, `ta_bool_expr`, `df_array`, `df_int_loop`, `df_bool_branch`,
   `cf_param`, `cf_struct`, `cf_generic`).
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
   `is_triple["x86_64-unknown-linux-gnu"]()` is true (`ta_triple`), and
   `is_gpu()` is a method of a value here (`ta_gpu_value`). `_arch()` is
   `"x86-64"` and `_os()` is `"linux"` (`f_arch`, `f_os`, `c_archs`).
   `is_64bit()` is true, and is no method of `CompilationTarget` (`m_64`,
   `m_32`, `m_be`).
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
10. **How much fits in a register.** `simd_width_of[X]()` is 16 divided by the
   bytes of an `X`, rounded down, so 0 for a larger one (`w_types`, `w_wide`,
   `w_struct2`, `w_struct3`). `X` is a type or a member of `DType` (`w_type`),
   and a type must be `TrivialRegisterPassable`: for `String`, a value, another
   name or nothing in the brackets, no declaration fits, `noMatchingInit`
   (`w_string`, `w_struct`, `w_value`, `w_kw`, `w_noargs`). With two
   declarations, `.float64` has no type to belong to (`w_short`), and the name
   alone is ambiguous (`w_assign`). A `CompilationTarget` may follow
   (`w_target`). `simd_byte_width()` is 16 and `simd_bit_width()` 128
   (`w_bytes*`). The answer is a constant like any other, the number of lanes of
   a vector too (`w_const`, `w_array`, `w_default`, `w_param_*`, `w_loop`), and
   not a known one (`w_known`, `w_where`). `bit_width_of[X]()` is the bits that
   an `X` takes, 8 for a `Bool` (`b_*`).
11. `size_of` and `align_of` are those of
   [layout](../layout/README.md) (`ta_size`). The number of processors is
   known at run time only, and at compile time it cannot be computed (`ta_cores*`, `c_cores_ct`). `debug_assert(c)` computes `c` and,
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

## The processor

The scripts build each program that names `CompilationTarget`,
`simd_width_of`, `simd_byte_width` or `simd_bit_width` for a plain x86-64 processor, `mojo build --target-cpu x86-64`
([one build](../../../docs/decisions/semantics-build.md#one-build)), so the
recorded answers are those of that processor wherever they are recorded. It has
`mmx`, `sse`, `sse2`, `fxsr`, `cx8`, `cmov` and `x87`; every `has_*()` is
`False` (`cf_plain`, `cf_plain_features`, `cf_arm`), so the portable branches
run (`cf_hash`, `cf_portable`).

Where the two branches do not compute the same, the output differs from that of
a build for the machine at hand: `cf_hash` prints 89 here, and another number
on a processor with `crc32q`. Such a program is to be compared with the output
of `--target-cpu x86-64`. The rule was found before that flag was in use, so
the other `cf_*` print the same on every processor.

## Machine instructions

`inlined_assembly[asm, ResultType, *Ts, constraints=c, has_side_effect=True](*args)`
and `llvm_intrinsic[intrin, ReturnType, *Ts, has_side_effect=True](*args)`:

- The texts are constant strings (`as_text_dynamic`, `as_const_text`,
  `as_constraints_int`), and `constraints` is only given by name and never left
  out (`as_no_constraints`, `as_constraints_plain`).
- The result type must be given (`as_no_type`) and be
  `TrivialRegisterPassable` (`as_result_string`), as `NoneType` is, and `None`,
  a value, is not (`as_none`, `li_statement`, `as_result_none`). It may be a
  type parameter (`as_generic`).
- Any number of arguments of any types may follow (`as_counts`,
  `li_many_types`, `as_transfer`), none by a name (`as_keyword_arg`). They are
  uses like any other (`as_uninit_arg`). More types in the brackets change
  nothing (`as_more_types`).

## Left out

What an `llvm_intrinsic` that is reached does is the feature
[instructions](../instructions/README.md). What an `inlined_assembly` does, and
the errors of one that is not valid, are not described. The model stops at one
as outside the subset.

The count of processors depends on the machine that runs the suite, and
`optimization_level` on the level, so only relations between them are recorded
(`ta_cores`, `df_opt`).

## Errors with no class

A failed instantiation with no reason (point 5) is recorded without a class.
[Reflection](../reflection/README.md#errors-with-no-class) proposes one.

## Probes

`df_*`: flags; `ta_*`: the target; `cf_*`: what the processor can do; `as_*`,
`li_*`: assembly and LLVM intrinsics in a branch that is not chosen; `w_*`,
`b_*`: widths; the other names of `processor_*`: more questions about the target.
