# Feature: test suites and assert_raises

A feature of the rule loop (#2053)
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)): the
parts of `std.testing` beyond the asserts, which are in
[asserts](../asserts/README.md) (#1824). It combines with settled rules:
errors and `raises` ([raising](../raising/README.md)), the `with` statement
([with](../with/README.md), #1821) and values that must be ended by hand
([destruction](../destruction/README.md)).

## Rule

This rule explains the recorded result of every probe in this folder
(steps 1 to 3 of the loop). The first hypothesis was that a suite skips the
functions that are no tests. It does not: **one `test_` function with the
wrong signature stops the whole suite before any test runs**.

1. **Finding tests.** `TestSuite.discover_tests[fs]()` takes a tuple of
   functions. `__functions_in_module()` is the tuple of all functions at the
   top level of the file but `main`, in the order of the file, those after
   `main` too (`ts_aftermain`, `ts_mainlen`). A `comptime` constant that holds
   it (`ts_discvar`) and a written tuple (`ts_twolist`, `ts_one`) work the
   same. The brackets are required (`ts_noparam`).
   - The tests are the functions whose names start with `test_`, in the order
     of the tuple. `test_` alone is one. `test`, `testing`, `_test_x`,
     `Test_y`, methods and nested functions are none (`ts_names`,
     `ts_nested`).
   - Each must be exactly `def f() raises`. With parameters, defaults, a
     result, parameters in brackets, overloads, a typed `raises E`, or
     **without** `raises`, the first such one makes the call raise
     `test function 'f' has nonconforming signature` (`ts_argsrun`,
     `ts_default`, `ts_ret`, `ts_generic`, `ts_overload`, `ts_typed`,
     `ts_nonraising`, `ts_nonraise_txt`, `ts_tuplebad`).
   - A function other than `main` cannot call
     `discover_tests[__functions_in_module()]`: it is in the tuple itself, and
     the compiler gives up (`ts_helperdisc`, `ts_testdisc`), unless `main` never
     reaches that function (`tl_unreached`).
   - The tuple has every other use of a tuple of functions too (`tl_listed`,
     `tl_values`).
2. **By hand.** `suite.test[f]()` adds a function of any name, again if it is
   there already (`ts_manual`, `ts_reg_in_loop`). One that does not raise
   fits here (`ts_nonraise_manual`), and so do a nested function, a static
   method and a function with its brackets filled, which the report calls by
   its bare name (`ts_nestedtest`, `ts_staticm`, `ts_genericinst`). Another
   type is `typeMismatch` (`ts_bad_manual`), and a function that captures is
   `valueAsType` (`ts_capture`).
3. **Skipping.** `suite.skip[f]()` skips every test of the name of `f`,
   before or after it was added (`ts_skip`, `ts_skipsame`, `ts_skipmany`).
   The arguments of the program choose too: `--only a b`, `--skip a b` or
   `--skip-all`. `cli_args=` replaces those arguments. Its first element is
   the name of the program, and everything after the flag is a name
   (`ts_cli_*`, `ts_oe1`, `ts_oe2`). It is an `Optional` of a list, `None` when it
   is left out (`ts_clinone`, `tl_args`), so a written list does not fit
   (`tl_args_literal`). `skip` wins over `--only`
   (`ts_cli_onlyskip`).
4. **Before the first test,** `run()` and `generate_report()` check, and
   raise the first of these errors (`ts_order_err3`, `ts_order_err4`):

   | Found | Text |
   | --- | --- |
   | a skipped function that is no test of the suite, first in the order of the calls | `trying to skip a test that is not registered in the suite: f` |
   | another flag | `invalid argument: x (expected '--only' or '--skip')` |
   | a flag with no name | `expected test name(s) after '--only' or '--skip'` |
   | `--skip-all` with a name | `'--skip-all' does not take any arguments` |
   | a name that is no test | `explicitly allowed test not found in suite: x`, or `skipped` |

5. **Running.** The tests run in order. An error that leaves one is kept, and
   the next one runs. `generate_report()` gives a `TestSuiteReport` and can be
   called again, which runs the tests again (`ts_gen2`). `run()` prints the
   report when nothing failed, or nothing with `quiet=True`, and otherwise
   raises an `Error` whose text is the report (`ts_catch`, `ts_quietfail`).
   `skip_all=True` skips every test, and so does each later call
   (`ts_genskipall`, `ts_quietskipall`). `quiet` is given by name only
   (`ts_quietpos`). `abandon()` ends the suite without running it
   (`ts_abandon`).
6. **The report** starts with an empty line and ends with a line break:

   ```text

   Running 3 tests for PATH
       pass [ 0.090 ] test_a
       fail [ 0.020 ] test_b
         the text of the error
       skip [ 0.001 ] test_c
   --------
   Summary [ 0.110 ] 3 tests run: 1 passed , 1 failed , 1 skipped
   Test suite' PATH 'failed!
   ```

   A space ends the first line, the `Summary` line and the last one, which is
   there only when a test failed. Each line of an error is
   indented by six spaces. A time is in milliseconds: whole microseconds,
   rounded down, and at least one (`ts_times`, `ts_printed`). `repr` gives
   `TestReport(name='q', result=TestResult.pass, duration_ns=5)` and
   `TestSuiteReport(passed=1, failed=2, skipped=0, total_duration_ns=N)`.
7. **A suite does not die by itself.** It must end with `run()` or
   `abandon()`, which consume it. A path that ends it in no other way is
   `missingExplicitDestruction`: a suite that is never run, one before a
   statement that may raise, and a call of `discover_tests` whose result is
   not used (`ts_implicit_destroy`, `ts_raisebefore`, `ts_rep_simple`,
   `ts_notcalled`, `tl_one_branch`). An error that a `try` handles leaves the
   suite as it was (`tl_try`). `s.run()` without `^` is `implicitCopy`
   (`ts_run_notransfer`). A suite can move (`ts_copy`), and is not `Writable`
   (`ts_printsuite`).
8. **`with assert_raises():`** ends the error that leaves its block. What the
   block built has died by then (`ar_order`). A block that ends, returns, or
   leaves a loop with no error raises
   `AssertionError: Didn't raise at PATH:LINE:COLUMN` (`ar_plain`,
   `ar_return`, `ar_loop`).
   - `contains=` takes a text, by name only (`ar_pos`, `ar_contains_lit`). An
     error whose text does not hold it goes on unchanged (`ar_contains`).
   - `assert_raises[E]()`, `error=` and `check=` are for a typed error, that
     which the block raises: a block that raises an `Error` does not fit `E`
     (`ar_type`, `ar_error`). `Error` in the brackets fits no other type
     (`tl_raises_error`). `error=` asks for an equal error, whose type is
     `Equatable` (`tl_raises_unequal`), and `check=` for one for which the
     function holds, which may capture (`tl_raises_forms`).
   - The function must be able to raise (`ar_noraise`), or the statement
     stands in a `try` (`ar_noraise2`).

The probes that print a report take the path and the times out of it first
(`report.template`), since both change from one run to the next.

## In the model

Each name is declared by a text in the language itself
([semantics-testing.md](../../../docs/decisions/semantics-testing.md)). The
model lets each test take one microsecond and writes `?` for the path. What it
does not do yet is in `behind.json`: a test that is a static method
(`ts_staticm`), and `location=` (`ts_location`).
