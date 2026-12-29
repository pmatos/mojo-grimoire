# Feature: property tests (`std.testing.prop`)

A feature of the rule loop (#2508)
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)): a
property test calls a function many times with values that a strategy draws
from a seeded generator. It combines with settled rules: random numbers
([random](../random/README.md)), errors ([raising](../raising/README.md)),
closures ([closures](../closures/README.md)), test suites
([test-suites](../test-suites/README.md)) and values that end
([destruction](../destruction/README.md)). `strategy` is a method that the
library adds to its own types from another file, as an extension does (#2503).

## Rule

This rule explains the recorded result of every probe in this folder (steps 1
to 3 of the loop). The first hypothesis was that an `Rng` holds a generator.
It holds nothing: **every `Rng` draws from the one generator that the program
shares, and `Rng(seed=s)` is `seed(s)` of `std.random`**. So the values are
those of point 4 of [random](../random/README.md), whose draws are called
`draw` here.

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
   `dtype` can be left out when a bound tells it (`rg_scalar_nodtype`,
   `rg_scalar_infer`).
   - A type of more than 64 bits keeps the low 64 bits of each bound and takes
     the smaller from the larger, in place of `max - min` (`wi_*`). So
     `rand_scalar[DType.int128](min=-5, max=10)` gives numbers far above 10:
     a likely compiler bug, see below.
3. **Floating point.** `rand_scalar` of such a type draws once, unless the
   bounds are equal. With `u` = `floor(draw / 2**11) * 2**-53` it gives
   `min * (1 - u) + max * u`, computed in `Float64`, each operation rounded, and
   then rounded to the type (`rg_float_*`, `rx_float*`). The defaults are the
   least and greatest finite numbers. An infinite bound gives an infinity or
   NaN, and NaN is not `min > max` (`rg_float_inf*`, `rg_float_nan`).
4. **`rand_bool(true_probability=0.5)`** draws once and gives `u < p`, for any
   `p` (`rg_bool*`). `rand_scalar[DType.bool]` is `rand_bool()` when its bounds
   are `False` and `True` (`rg_scalar_bool`, `rg_equal_bool`).
5. **A strategy** is a value of a type that conforms to `Strategy`: it has a
   `comptime Value`, which is `Copyable` and `Deinitable`, and a method
   `value(mut self, mut rng: Rng) raises -> Self.Value`. The usual freedom of a
   conformance holds: `self` and `rng` may be read only, and the method need not
   raise or may name its result (`ow_nonraising`, `ow_read_*`, `ow_out_result`),
   but it raises no typed error and has no further parameter
   (`ow_typed_raise`, `ow_extra_param`). The trait is `Movable` and
   `Deinitable` (`de_moves*`).
6. **Strategies of the library.** Each is a static method. The arguments but
   the first of a list's have names only (`*_pos`). None can be copied, and
   each needs a variable to give a value (`sv_copy*`, `sv_temporary`).

   | Call | Its `value` |
   | --- | --- |
   | `SIMD[dtype, n].strategy(min=, max=)` | `n` times `rand_scalar[dtype]`, from the first element on (`sv_*`). Bounds in the wrong order are an error of `value`, not of `strategy` (`sv_swapped`) |
   | `List[T].strategy(inner, min_len=0, max_len=Int.MAX)` | a list of `inner`'s values (`ls_*`) |
   | `String.strategy(min_len=0, max_len=Int.MAX, unicode=False, only_printable=False)` | a text (`st_*`) |
   | `String.ascii_strategy(min_len=, max_len=, only_printable=)`, `String.utf8_strategy(min_len=, max_len=)` | the same, with `unicode` settled (`st_ascii`, `st_utf8`) |
   | `Codepoint.strategy(unicode=False, only_printable=False)` | a code point (`cp_value`). It has the method, but does not conform to `Strategy`: `test` and `List.strategy` reject it (`cp_test`, `cp_list`) |

   - `Int`, `UInt` and every `Scalar` are vectors of length 1. `Bool`,
     `Optional`, `Dict`, `Array` and `Tuple` have no `strategy`
     (`sv_boolname`, `sv_no_*`).
   - `T` of the list is not used: `List[Int].strategy(Int8.strategy())` gives a
     `List[Int8]` (`ls_mismatch`). It must be there (`ls_bare`).
   - **Lengths.** A negative length, or `min_len > max_len`, raises
     `Invalid min/max for list length`, or `string length`, when the strategy is
     made (`ls_swapped`, `ls_negative*`, `st_swapped`). So `strategy` of a
     list or a text raises (`ls_noraise`, `st_noraise`) and that of a vector
     or a code point does not. Then `max_len` is at most 100.
   - **A list** has `min_len` values, and after them one more for as long as it
     is shorter than `max_len` and `rand_bool` gives `True` with the
     probability `1 - 1 / (1 + a)`, where `a` is `(min_len + max_len) / 2`.
     The question comes before each value, and is not asked at the full
     length (`ls_lengths`, `ls_min*`, `ln_chance`). A `min_len` above
     100 gives just that length (`ls_long*`).
   - **A text** has `rand_int(min=min_len, max=max_len)` code points
     (`st_lengths`). So a `min_len` above 100 makes every `value` raise
     `invalid min/max` (`st_long*`). Each code point is one number: from
     0 to 127, from 32 to 126 with `only_printable`, and from 32 to 65535 with
     `unicode`, where one from 0xD800 to 0xDFFF is drawn again and
     `only_printable` changes nothing (`st_unicode*`, `st_codepoints_long`,
     `cp_value`).
7. **`PropTestConfig(runs=100, seed=None)`** takes names only. `runs` and
   `seed` are fields, both `Int`: with no seed, `seed` is one that nobody can
   say (`cf_fields`, `cf_seed_*`). It is copied with `copy()`, and cannot be made
   at compile time (`cf_copy*`, `cf_comptime*`).
   `PropTest()` or `PropTest(config=c^)` takes it over; a `PropTest` moves
   only (`cf_config_*`, `cf_test_*`).
8. **`t.test(strategy, f)`** makes an `Rng` with the seed of its configuration, and then
   `runs` times calls `f` with a new value of the strategy (`pt_same_as_rng`,
   `pt_few_runs`). Each `test` starts from the seed again (`pt_twice`), and what
   `f` draws or seeds itself changes the values after it (`pt_shared`,
   `pt_seeded_inside`, `pt_inside`).
   - `f` is an argument, not a parameter in brackets (`pt_brackets`). It takes
     the value, as `var` or to read, gives nothing, and may raise an `Error`
     (`pt_var*`, `pt_read_list`, `pt_nonraising`). `mut`, `ref`, a typed error,
     another type, a result, a second parameter and open parameters in
     brackets are `typeMismatch` (`pt_mut` to `pt_default_param`), and an
     overloaded name is `ambiguousCall` (`pt_overloaded`).
   - It can be a function, a static method, a nested function, a lambda, a
     closure with any captures, or a parameter of the type of a function trait
     (`pt_static`, `pt_lambda*`, `pt_capture_*`, `pt_function_given`). A
     variable or a parameter of a function type `def(Int32) raises thin`, a
     struct with `__call__` and a method of a value are `typeMismatch`
     (`pt_function_variable`, `pt_function_param`, `pt_callable_struct`,
     `pt_method`).
   - `test` always raises, also if `f` does not (`pt_nonraising_main`).
9. **Errors.** An error of `f` ends the test at once; no smaller value is
   looked for (`er_once`). `test` raises an `Error` with the text below, where
   `Runs` counts the calls that went well (`er_text`, `er_last_run`):

   ```text
   PropTestError:
   	Runs: 2
   	Seed: 1
   	Error: the text of the error
   ```

   A space ends the first line, a tab starts the others, and no line break
   ends the text. An error of the strategy's `value` leaves `test` unchanged
   (`er_strategy*`).
10. **Moves and ends.** The strategy is taken over and dies when `test` ends,
    also with an error (`de_order*`, `de_no_runs`). Each value moves once, into
    the call, and is never copied. It dies there, before the next is made
    (`de_moves*`). The values of a list move once into it (`de_moves_read`), and a
    strategy moves once into that of a list, and nowhere else.
11. **Names.** `Rng`, `PropTest`, `PropTestConfig` and `Strategy` are in
    `std.testing.prop` and must be imported (`im_*`). `std.testing` has none
    of them. The method `strategy` is there only in a file that imports the
    right name. Without it, `Int8.strategy` is `unknownAttribute`.
    - `from M import x` shows the strategies of `M` and those of the module that
      declares `x`. `from M import *` shows those of `M` at once, and those of
      the module that declares `x` once the text above has used `x`
      (`vi_star_*`). `import M` and `from P import M` show none (`vi_import_package`,
      `vi_from_package`, `vi_package_name_used`).
    - The module `std.testing.prop.strategy` declares `Strategy` and has
      all four types. Its modules `simd_strategy`, `list_strategy` and
      `string_strategy` have only their own, the last one `String` and
      `Codepoint`. `std.testing.prop`, its `random` and its `runner` have none.
      So `from std.testing.prop import Strategy` shows all, with `as` too;
      `from std.testing.prop import PropTest` shows none, and neither does
      `from std.testing.prop import *` in a file that never names `Strategy`.
    - An import inside a function counts once the name is used
      (`vi_inside_*`). In a file that another one imports, any `from M import x`
      counts only once something that the program uses there has used
      `x` (`vm_module_*`), and a file that imports it sees nothing through it
      (`vm_through_module`), unless it takes `Strategy` itself from there
      (`vm_reexported`).

    These are the rules of extensions (#2503), whose folder has them for the
    types of a program.

## Predictions

A program of 90 lines follows points 1 to 6 and 8. It gave every number, list
and text of 12 random programs with 216 tests, on random strategies up to two
lists deep, random seeds and bounds, and the next number of the shared
generator after each test. They were the same at `-O0`.

## Likely compiler bugs

The probes record what the compiler does. Two have a draft for the human:

| What | Record |
| --- | --- |
| Numbers outside the bounds for a type of more than 64 bits (`wi_signed`, `wi_edges`, `wi_strategy`) | [issue-2508-wide-bounds.json](../../../docs/conformance/compiler-bugs/issue-2508-wide-bounds.json) |
| `Codepoint.strategy()` is no `Strategy` (`cp_test`) | [issue-2508-codepoint-strategy.json](../../../docs/conformance/compiler-bugs/issue-2508-codepoint-strategy.json) |

A text strategy with a `min_len` above 100, which always raises (`st_long`), was
reported by others as `modular/modular#8049`. Modular closed it on 2026-12-16
without a fix, since this module is experimental and "will likely be replaced
entirely".

## Not recorded

| What | Why |
| --- | --- |
| The values of a test without a seed | nobody can say them |
| The text of an error of an assert in `f` | it has the path of the file; `pt_assert` prints the rest |
