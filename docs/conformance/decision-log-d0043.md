# D-0043 in detail: a function with a function as its parameter given for a bound

[The D-0043 ruling](decision-log.md#d-0043-a-function-with-a-function-as-its-parameter-given-for-a-bound-provisional)
lands before the change of the model that follows it, which lists the programs.

## Summary

- Date: 2026-12-30, written down on 2027-01-02
- Mojo release and commit: nightly 1.4.0.dev2026121305 (`bc7fccf2`)
- Programs: `fp_function_param`, `fp_function_param_named_type` and `fp_function_param_none` of
  [lambda-forms-types](../../tests/sweep/lambda-forms-types/README.md).
- Compiler: rejects a function whose parameter in brackets is a function, for the bound
  that has the same text.
- Model: accepts it.
- Classification: compiler bug, [ruled by the human](https://github.com/pmatos/mojo-grimoire/issues/2504)
  on 2026-12-30 (#2504), provisional.
- Decision and rationale: the same text as a `thin` type takes the function
  (`fp_function_param_thin`), and the bound takes a `lambda` with the same parameter
  (`fp_function_param_lambda`). The error gives the function's type, and it is that of the bound.
- Upstream report: [draft](compiler-bugs/issue-2504-function-parameter.json) awaiting the human.

## The programs

| Function type | Given | Compiler | Model |
| --- | --- | --- | --- |
| `F: def[g: def(Int) thin -> Int](Int) -> Int` | the function `k` with that head | `typeMismatch` | accepted |
| the same with a name for the type of `g`, or `g: def() thin -> Int` | `k` | `typeMismatch` | accepted |
| `f: def[g: def(Int) thin -> Int](Int) thin -> Int` | `k` | accepted | accepted |
| the bound of the first row | a `lambda`, with or without types | accepted | accepted |
