# D-0040 in detail: a `lambda` whose result names its parameter

[The D-0040 ruling](decision-log.md#d-0040-a-lambda-whose-result-names-its-parameter-provisional)
lands before the change of the model that follows it, which lists the programs.

## Summary

- Date: 2026-12-30, written down on 2027-01-02
- Mojo release and commit: nightly 1.4.0.dev2026121305 (`bc7fccf2`)
- Programs: none recorded, since the error comes after the checks and has no class. The
  record has the reproducer.
- Compiler: fails with `redeclaration of parameter "n"` on
  `var f = lambda [n: Int](x: Int): Array[Int, n](fill=x)`, or rejects every call of
  `lambda [T: …](x: T): x`.
- Model: takes the type of the body as the result, `-> Array[Int, n]` or `-> T`.
- Classification: compiler bug, [ruled by the human](https://github.com/pmatos/mojo-grimoire/issues/2504)
  on 2026-12-30 (#2504), provisional.
- Decision and rationale: with the result written the program works, and so
  does a `lambda` whose result type names no parameter, `lambda [n: Int](x: Int): [x, n]`. The
  message speaks of code that the compiler made itself.
- Upstream report: [draft](compiler-bugs/issue-2504-lambda-result.json) awaiting the human.

## The programs

| Program | Compiler | Model |
| --- | --- | --- |
| `lambda [n: Int](x: Int): Array[Int, n](fill=x)`, `f[2](7)` | invalid code | `[7, 7]` |
| the same as a `comptime` constant | invalid code | `[7, 7]` |
| `lambda [T: ImplicitlyCopyable & Deinitable & Writable](x: T): x`, `same(3)` | rejected | `3` |
| `lambda (x: Some[Copyable & Writable & Deinitable]): x.copy()` | rejected | accepted |
| the first with `-> Array[Int, n]` (`lg_result_array`) | `[7, 7]` | `[7, 7]` |
| `lambda [n: Int](x: Int): [x, n]` (`lg_result_inferred_list`) | accepted | accepted |
