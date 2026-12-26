# Feature: the asserts of std.testing

Part of the feature "everyday functions" (#1824) of the rule loop
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)),
whose main page is [functions](../functions/README.md). Programs use these
functions to check themselves, so most of them only need the case that
holds.

## Rule

This rule explains the recorded result of every probe in this folder.

1. **Names.** They must be imported, as in
   `from std.testing import assert_equal`; `unknownVariable` otherwise
   (`as_noimp`). Each one can raise, so a call where nothing handles it is
   `raisingCall` (`as_noraise`).
2. **What holds does nothing** (`as_eq`, `as_optional`). What does not
   hold raises an `Error`; uncaught, the program ends with status 1
   (`as_uncaught`, `as_uncaught_true`).
3. **`assert_equal(a, b)` and `assert_not_equal(a, b)`** take two values of
   one type that is `Equatable` and `Writable`, by reference, and call
   `==` once (`as_eq_Cok`). The second converts to the type of the first,
   as `max` does: a literal, or a value for an `Optional` (`as_eq_mix2`,
   `as_optional`). `assert_equal` has several declarations, so anything else is
   `noMatchingInit` (`as_eq_ty`, `as_eq_T`, `ae_noeq`, `ae_mm`). `assert_not_equal` has
   one, and its errors are those of point 4 (`ne_*`).
4. **`assert_true(x)` and `assert_false(x)`** take anything `Boolable`
   (`as_true_int`, `as_true_list`, `ae_boolo`). Anything else is
   `typeMismatch` (`ae_booln`), as is a message that is no string (`at_msg`), and a
   wrong number of arguments `arityMismatch` (`ae_zero`, `ae_three`, `at_message_two`).
5. **`assert_almost_equal(a, b)`** takes floats and holds when
   `isclose(a, b)` does, point 5 of [math](../math/README.md), with `atol=`
   and `rtol=` (`as_alm`, `as_alm_tol`) and `equal_nan=` (`na_t22`), which
   are given by keyword only: a third argument is the message (`na_t19`).
6. **A message** is the last argument or `msg=` (`na_t0`, `na_t9`), and is evaluated whether
   or not the assert holds (`as_order`). It must be a string
   (`as_wrongmsg`). An empty message counts as none for `assert_equal`, but
   for `assert_true` it stands in place of the text (`ae_msg`).
   The other parameters are `lhs` and `rhs`, and `val` for `assert_true` and
   `assert_false` (`na_t1`, `na_t8`).
7. **`with assert_raises():`** holds when its body raises, and with
   `contains=` when the text of the error has that part (`as_raises`,
   `as_raises_contains`). Another error passes through unchanged
   (`as_raises_contains_no`).
8. **`location=`** gives any of them an `Optional[SourceLocation]`. It is evaluated
   where it is written, whether or not the assert holds (`lo_order`), and the
   error has that place instead of the one of the call, with its own name of a file
   (`lo_made`). `None` stands for the place of the call (`lo_none`). Only the name gives it
   (`lr_fifth`). A value of another type is `typeMismatch`, and
   `noMatchingInit` for `assert_equal` and `assert_raises` (`lr_*`).

## The text of the error

The text starts with `At FILE:LINE:COLUMN: `, the place of the opening
parenthesis of the call, with the full path of the file. That is the one before
the arguments, after a blank or brackets if there are any (`at_blank`,
`at_brackets`), of the call as it is written, in whatever function it stands
(`at_inlined`, `at_generic`, `at_line`), also through the module (`at_module`). A recorded result
would hold the path of the machine that recorded it, so most probes print
`caught` for the error, `as_text_*` print its text from `.mojo:` on, and
`ae_*` say whether it ends as the table says.

| Assert | Text after the place |
| --- | --- |
| `assert_equal(1, 2)` | ``AssertionError: `left == right` comparison failed:``, then the lines `   left: 1` and `  right: 2` |
| `assert_not_equal(1, 1)` | the same with ``left != right`` |
| either with a message | one more line, `  reason: MESSAGE` |
| `assert_true(False)` | `AssertionError: condition was unexpectedly False` |
| `assert_false(True)` | `AssertionError: condition was unexpectedly True` |
| either with a message | `AssertionError: MESSAGE` |
| `assert_almost_equal(1.0, 1.1)` | `AssertionError: 1.0 is not close to 1.1 with a diff of 0.10000000000000009`, then ` (MESSAGE)` |
| `with assert_raises():` that ends | `AssertionError: Didn't raise at` and the place |

The path can also be that of a file with the same name and text that was
built earlier in another directory: a likely compiler bug,
[issue-1824-location.json](../../../docs/conformance/compiler-bugs/issue-1824-location.json).

## In the model

The model follows points 1 to 8 and the table. It leaves the name of the file open:
its errors start with `At ?.mojo:16:21: `, and with `At ?: ` where it cannot tell
the column, in a line with a t-string that holds a call.

## Not recorded

- `TestSuite`, which finds the tests of a file at compile time, and the other
  forms of `assert_raises`: their rule is in
  [test-suites](../test-suites/README.md) (#2053).
- Errors that have no class yet:

  | Program | The compiler's first error |
  | --- | --- |
  | `assert_almost_equal(1, 2)` | `function instantiation failed: constraint failed: isclose only supports floating-point types` |
