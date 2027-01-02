# D-0039 in detail: a `lambda` that owns a value moved into it, given to a variable

[The D-0039 ruling](decision-log.md#d-0039-a-lambda-that-owns-a-value-moved-into-it-given-to-a-variable-provisional)
lands before the change of the model that follows it, which lists the programs.

## Summary

- Date: 2026-12-30, written down on 2027-01-02
- Mojo release and commit: nightly 1.4.0.dev2026121305 (`bc7fccf2`)
- Programs: `lg_capture_move`, `lg_capture_move_once`, `lg_move_list_plain`,
  `lg_move_list_optional`, `lg_plain_list_var_arg`, `lg_plain_list_field_var`, `lg_owner_fieldwise`,
  `lg_owner_default_capture`, `lg_owner_unique_reg` and `lg_owner_unique_reg_arg` of
  [lambda-forms](../../tests/sweep/lambda-forms/README.md).
- Compiler: rejects a `lambda` that owns what cannot be copied implicitly, such as a
  `List`, where a value is taken: in a variable, for a `var` argument, in a field or an
  `Optional`. The error is that of an implicit copy.
- Model: accepts it, and moves the closure.
- Classification: compiler bug, [ruled by the human](https://github.com/pmatos/mojo-grimoire/issues/2504)
  on 2026-12-30 (#2504), provisional.
- Decision and rationale: the `lambda` is a temporary that nothing else uses,
  and other temporaries are moved in these places. With `^` after the `lambda`, or as a nested
  `def`, the program works. When all that the `lambda` holds can be copied, no copy is seen to run.
- Upstream report: [draft](compiler-bugs/issue-2504-lambda-owner-copied.json) awaiting the human.

## The programs

| Program | Compiler | Model |
| --- | --- | --- |
| `var f = lambda {var xs^} -> Int: len(xs)`, also with brackets or `{var^}` | `implicitCopy` | accepted |
| the same for a `var` argument, a field or `Optional(…)` | `implicitCopy` | accepted |
| `var f = (lambda {var xs^} -> Int: len(xs))^` | accepted | accepted |
| called where it stands, as a `read`, `mut` or `ref` argument, in a `ref`, or thrown away | accepted | accepted |
| `def f() {var xs^} -> Int: return len(xs)` | accepted | accepted |
| the same `lambda` with a `String` in place of the list | accepted, no copy runs | accepted |

A variable that holds such a closure is not copied implicitly, on either side: `var g = f` is `implicitCopy`, also as the
last use of `f`, and needs `f^`.
