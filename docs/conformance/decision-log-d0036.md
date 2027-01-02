# D-0036 in detail: a `var` capture whose type is an associated type of a parameter

[The D-0036 ruling](decision-log.md#d-0036-a-var-capture-whose-type-is-an-associated-type-of-a-parameter-provisional)
is what the model did before the entry was written.

## Summary

- Date: 2026-12-30, written down on 2027-01-02
- Mojo release and commit: nightly 1.4.0.dev2026121305 (`bc7fccf2`)
- Programs: `ch_assoc`, `ch_assoc_unchanged`, `ch_assoc_moved`, `ch_assoc_lambda_var`, `ch_assoc_self` and
  `ch_closure_of_plain_branch` of [lambda-forms-changes](../../tests/sweep/lambda-forms-changes/README.md), which its `behind.json` lists.
- Compiler: rejects a closure that captures by `var` a variable whose type is an
  associated type of a parameter, `K.Item`, with `cannot capture item because its type is
  not a parameter reference`.
- Model: accepts it. The closure is held as one over a type parameter with the
  bounds of `Item`.
- Classification: compiler bug, [ruled by the human](https://github.com/pmatos/mojo-grimoire/issues/2504)
  on 2026-12-30 (#2504), provisional.
- Decision and rationale: the error names a limit of the implementation, not
  a rule: the same variable is captured by `imm`, `mut` or `ref`, and by `var` inside a tuple
  or an `Optional`, and `K.Item` has every trait that the capture needs.
- Upstream report: [draft](compiler-bugs/issue-2504-associated-type-capture.json) awaiting the human.

## The programs

In each, `x` has the type `K.E`, where `K` is a parameter and `E` is bounded by
`ImplicitlyCopyable & Writable & Deinitable`.

| Capture | Compiler | Model |
| --- | --- | --- |
| `{var x}`, changed or not, `{var x^}` and `{var}` | rejected | accepted |
| `lambda {var x}: print(x)` | rejected | accepted |
| `{var x}` in a default method, where `x` is a `Self.E` | rejected | accepted |
| `{imm x}`, `{mut x}`, and a `lambda` with no list | accepted | accepted |
| `{var x}` where `x` is `(a.get(), 3)` or `Optional(a.get())` | accepted | accepted |
| `{var x}` in a function with no parameter, where `I.E` is `Int` | accepted | accepted |
