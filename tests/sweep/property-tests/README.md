# Feature: property tests (`std.testing.prop`)

A feature of the rule loop (#2508)
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)): a
property test calls a function many times with values that a strategy draws
from a seeded generator. It combines with settled rules: random numbers
([random](../random/README.md)), errors ([raising](../raising/README.md)),
closures ([closures](../closures/README.md)), test suites
([test-suites](../test-suites/README.md)) and values that end
([destruction](../destruction/README.md)). The probes are in three folders:

| Folder | Its rule |
| --- | --- |
| this one | the generator, the test, its configuration and its errors |
| [property-tests-strategies](../property-tests-strategies/README.md) | strategies, the library's and a program's own, and when values end |
| [property-tests-names](../property-tests-names/README.md) | imports, and which file sees the method `strategy` |

## Rule

This rule explains the recorded result of every probe. The first hypothesis was
that an `Rng` holds a generator. It holds nothing: **every `Rng` draws from the
one generator that the program shares, and `Rng(seed=s)` is `seed(s)` of
`std.random`**. So the values are those of point 4 of
[random](../random/README.md), whose draws are called `draw` here.

1. **`Rng(seed=s)`** takes an `Int`, by name only. It seeds the shared
   generator at once, even when the `Rng` is never used (`rg_seeds`,
   `rg_made_late`). Two of them, `random_ui64` and `shuffle` all take turns on
   the same draws (`rg_two`, `rg_shared`, `rg_shuffle`); a `Random` does not
   (`rg_generator`). An `Rng` moves but has no copy (`rg_move`, `rg_copy*`), is
   not `Writable`, and does not work at compile time (`rg_comptime_*`). Its
   four methods change it, so they need a variable (`rg_temporary`,
   `rg_immutable`). They raise, making one does not (`rg_noraise_*`). Their
   arguments have names only (`rg_*_pos`).
2. **`rand_int(min=, max=)`, `rand_uint(min=, max=)`** and
   **`rand_scalar[dtype](min=, max=)`** of an integer type give a number from
   `min` to `max`, both included, which is `min + n` for the number `n` that
   `random_ui64(0, max - min)` gives (`rg_ints`, `rg_uints`, `rg_reject`,
   `rg_scalar_ints`, `rx_int`). The defaults are the ends of the type. If
   `min > max` the call raises `invalid min/max`, and if they are equal the
   result is `min`; neither draws (`rg_swapped*`, `rg_equal*`).
   `dtype` can be left out only when a bound tells it (`rg_scalar_nodtype`,
   `rg_scalar_infer`, `rg_scalar_half`, `rg_scalar_none`), and two bounds of
   different types do not fit (`rg_scalar_conflict`).
   - A type of more than 64 bits keeps the low 64 bits of each bound and takes
     the smaller from the larger, in place of `max - min` (`wi_*`). So
     `rand_scalar[DType.int128](min=-5, max=10)` gives numbers far above 10:
     a likely compiler bug, see below.
3. **Floating point.** `rand_scalar` of such a type draws once, unless the
   bounds are equal. With `u` = `floor(draw / 2**11) * 2**-53` it gives
   `min * (1 - u) + max * u`, computed in `Float64`, each operation rounded, and
   then converted to the type (`rg_float_*`, `rx_float*`). That rounds once for
   `Float32` and `Float16` (`rg_float16_ties`). For `BFloat16` it rounds twice,
   first to `Float32`, as the compiler converts every `Float64` of the running
   program (`rg_bfloat16_ties`, `rg_bfloat16_cast`, and point 7 of
   [floats](../floats/README.md)): the compiler bug of
   [D-0030](../../../docs/conformance/decision-log-d0030.md). The model rounds once.
   The defaults are the least and greatest finite numbers. An infinite bound
   gives an infinity or NaN, and NaN is not `min > max` (`rg_float_inf*`,
   `rg_float_nan`).
4. **`rand_bool(true_probability=0.5)`** draws once and gives `u < p`
   (`rg_bool*`). A `p` below 0 or above 1 gives `False` or `True` without a draw
   (`rg_bool_low`, `rg_bool_high`), but 0, 1 and NaN draw (`rg_bool_edges`,
   `rg_bool_nan`). `rand_scalar[DType.bool]` is `rand_bool()` when its bounds
   are `False` and `True` (`rg_scalar_bool`, `rg_equal_bool`).
5. **`PropTestConfig(runs=100, seed=None)`** takes names only. `runs` and
   `seed` are fields, both `Int`: with no seed, `seed` is one that nobody can
   say (`cf_fields`, `cf_seed_*`). It is copied with `copy()`, and cannot be made
   at compile time (`cf_copy*`, `cf_comptime*`). So it is no default value of
   a parameter either (`cf_default_argument`).
   `PropTest()` or `PropTest(config=c^)` takes it over; a `PropTest` moves
   only (`cf_config_*`, `cf_test_*`).
6. **`t.test(strategy, f)`** makes an `Rng` with the seed of its
   configuration, and then `runs` times calls `f` with a new value of the
   strategy (`pt_same_as_rng`, `pt_few_runs`). Each `test` starts from the seed
   again, also when it calls `f` not once (`pt_twice`, `pt_no_runs_seed`), and
   after its arguments are evaluated (`pt_seed_late`, `pt_args_then_seed`). What
   `f` draws or seeds itself changes the values after it (`pt_shared`,
   `pt_seeded_inside`, `pt_inside`).
   - `f` is an argument, not a parameter in brackets (`pt_brackets`). It has
     one parameter for the value, as `var` or to read, which may be positional
     only. It gives nothing, and may raise an `Error` (`pt_var*`,
     `pt_read_list`, `pt_positional_only`, `pt_nonraising`,
     `pt_error_typed_as_error`). `mut`, `ref`, another error, another type, a
     result, `Never`, a second parameter, a keyword-only one and `*xs` are
     `typeMismatch` (`pt_mut` to `pt_default_param`, `pt_never_result`,
     `pt_keyword_only`, `pt_variadic`).
   - It can be a function, a static method, a nested function, a lambda, a
     closure with any captures, a `comptime` name of a function, or a parameter
     of the type of a function trait (`pt_static*`, `pt_lambda*`,
     `pt_capture_*`, `pt_function_comptime*`, `pt_function_given`). A lambda
     need not give the type (`pt_lambda_untyped`).
   - A generic function must have its brackets filled, also those with a
     default (`pt_generic_*`, `pt_dtype_*`, `pt_default_generic`, `pt_some`,
     `pt_print`). An overloaded name is `ambiguousCall` (`pt_overloaded`,
     `pt_static_overloaded`).
   - A *value* of a function type is `typeMismatch`: a variable, an element of
     a list, `f if c else g`, and a parameter `def(Int32) raises thin`
     (`pt_function_variable`, `pt_function_list`, `pt_function_ternary`,
     `pt_function_param`). A nested function that calls it is not
     (`pt_function_wrapped`). A struct with `__call__` and a method of a value
     are `typeMismatch` too (`pt_callable_struct`, `pt_method`).
   - `f` is only read. A closure is neither copied nor moved, and can be used
     again (`de_closure_*` of the strategies).
   - `test` always raises, also if `f` does not (`pt_nonraising_main`).
7. **Errors.** An error of `f` ends the test at once; no smaller value is
   looked for (`er_once`). `test` raises an `Error` with the text below, where
   `Runs` counts the calls that went well (`er_text`, `er_last_run`):

   ```text
   PropTestError:
   	Runs: 2
   	Seed: 1
   	Error: the text of the error
   ```

   A space ends the first line, a tab starts the others, and no line break
   ends the text. An error of the strategy's `value` leaves `test` unchanged,
   however deep the strategy is (`er_strategy*`, `er_list_inner`,
   `er_text_long`). The next draw of the program follows the last one of the
   test (`er_state_after`).
8. **Two errors in one program** come in the general order (`tw_*`): in one
   call the name `strategy` first, then an argument that does not fit, then an
   implicit copy, then that the call may raise; and statement after statement.

## Predictions

A program of 90 lines follows this rule and that of the strategies. It gave
every number, list and text of 12 random programs with 216 tests, on random
strategies up to two lists deep, random seeds and bounds, and the next number of
the shared generator after each test. A second set of 8 programs with 128
configurations adds functions that raise and that draw, strategies of the
program around the library's, a `PropTest` used twice, unicode texts and
lengths above 100; `gr_*` are three of them. Both sets agreed, also at `-O0`.

## Likely compiler bugs

The probes record what the compiler does. Two have a draft for the human, who
ruled on both on 2026-12-30:

| What | Ruling | Record |
| --- | --- | --- |
| Numbers outside the bounds for a type of more than 64 bits (`wi_signed`, `wi_edges`, `wi_strategy`) | the model follows the compiler, since nobody can know which numbers a fixed library would draw | [issue-2508-wide-bounds.json](../../../docs/conformance/compiler-bugs/issue-2508-wide-bounds.json) |
| `Codepoint.strategy()` is no `Strategy` (`cp_test`) | a compiler bug: the model is to accept such tests | [issue-2508-codepoint-strategy.json](../../../docs/conformance/compiler-bugs/issue-2508-codepoint-strategy.json) |

The model still rejects `cp_test`, as the compiler does. The departure needs its entry in
the decision log on `main` first, and then lands in a PR of its own.

A text strategy with a `min_len` above 100, which always raises (`st_long`), was
reported by others as `modular/modular#8049`. Modular closed it on 2026-12-16
without a fix, since this module is experimental and "will likely be replaced
entirely".

## Not recorded

| What | Why |
| --- | --- |
| The values of a test without a seed | nobody can say them |
| The text of an error of an assert in `f` | it has the path of the file; `pt_assert` prints the rest |
| `rand_scalar` of the four FP8 types | the compiler fails in its backend, since it cannot compare them ([issue-1028-float8-compare.json](../../../docs/conformance/compiler-bugs/issue-1028-float8-compare.json)) |

## Status

The model agrees with 589 of the 598 probes of the three folders. The other
nine are in the lists of the sweep. None is of this feature's own rule:

| Probe | What the model lacks |
| --- | --- |
| `rg_bfloat16_ties` | nothing: it rounds once, as D-0030 says |
| `pt_function_param` | a parameter in brackets of a function type is no value for a bound (`lt_parameter` of [closures-types](../closures-types/README.md)) |
| `ow_other_name` | a call through a bound follows the names that the trait writes, also when a member stands in the method's signature (`ln_keyword` of [associated-types](../associated-types/README.md)) |
| `ow_trait_default_value`, `ow_trait_value_lambda`, `ow_trait_value_list` | a trait gives a value to a member that its parent asks for (`at_child_default` of [associated-types](../associated-types/README.md)) |
| `sv_no_tuple` | `Tuple[Int8, Int8].f(…)` is outside the subset |
| `tw_config_and_strategy`, `tw_conformance_and_use` | which of two errors comes first ([error-order](../error-order/README.md)) |

150 more programs join strategies with structs, traits, closures, collections,
generic functions and errors. The first run disagreed on 44. What they found is
in the rules of function bounds: `lt_*` of
[closures-types](../closures-types/README.md) and `ln_*` of
[associated-types](../associated-types/README.md) keep it as small programs. All
150 agree now.
