# D-0044 in detail: two unnamed parameters in a function type

[The D-0044 ruling](decision-log.md#d-0044-two-unnamed-parameters-in-a-function-type-provisional)
lands before the change of the model that follows it, which lists the programs.

## Summary

- Date: 2026-12-30, written down on 2027-01-02
- Mojo release and commit: nightly 1.4.0.dev2026121305 (`bc7fccf2`)
- Programs: `fp_unnamed_two`, `fp_unnamed_two_thin` and `fp_unnamed_two_unused` of
  [lambda-forms-types](../../tests/sweep/lambda-forms-types/README.md).
- Compiler: rejects a function type with two unnamed parameters in brackets, used or
  not, with `invalid redefinition of ''`.
- Model: accepts it. Such a parameter is given by position only, as one alone is.
- Classification: compiler bug, [ruled by the human](https://github.com/pmatos/mojo-grimoire/issues/2504)
  on 2026-12-30 (#2504), provisional.
- Decision and rationale: one unnamed parameter is accepted, and so are
  several unnamed arguments, `def(Int, Int) -> Int`. No program can use the name `''`, so two of
  them are no conflict.
- Upstream report: [draft](compiler-bugs/issue-2504-unnamed-parameters.json) awaiting the human.

## The programs

| Program | Compiler | Model |
| --- | --- | --- |
| `F: def[Int, Bool](Int) -> Int`, called `f[2, True](3)` | `duplicate` | accepted |
| the same as a `thin` type | `duplicate` | accepted |
| the type in a function that is never called | `duplicate` | accepted |
| `F: def[Int](Int) -> Int` | accepted | accepted |
