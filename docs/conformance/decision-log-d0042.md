# D-0042 in detail: a `lambda` without types for a function type given by a name

[The D-0042 ruling](decision-log.md#d-0042-a-lambda-without-types-for-a-function-type-given-by-a-name-provisional)
lands before the change of the model that follows it, which lists the programs.

## Summary

- Date: 2026-12-30, written down on 2027-01-02
- Mojo release and commit: nightly 1.4.0.dev2026121305 (`bc7fccf2`)
- Programs: `ld_named_thin_call`, `ld_named_thin_param`, `ld_named_bound_thin`, `ld_named_bound`,
  `ld_named_bound_call`, `ld_named_bound_default_only`, `ld_named_context_some`,
  `ld_named_context_and_names`, `ld_named_context_field` and `ld_named_context_append` of
  [lambda-forms-defaults](../../tests/sweep/lambda-forms-defaults/README.md).
- Compiler: rejects a `lambda` with no types for an argument of type `Fold`, for a bound
  `F: Fold`, for a parameter in brackets and as the default value of an argument bounded by `F: Fold`.
- Model: gives the `lambda` the types of the function type that the name stands for.
- Classification: compiler bug, [ruled by the human](https://github.com/pmatos/mojo-grimoire/issues/2504)
  on 2026-12-30 (#2504), provisional.
- Decision and rationale: the same name gives the types to a variable, a
  result, the element of a list and the default value of an argument of type `Fold`, and a bound
  `F: Fold & ImplicitlyCopyable` gives them too. The note of the error says what `Fold` is.
- Upstream report: [draft](compiler-bugs/issue-2504-named-function-type.json) awaiting the human.

## The programs

`Fold` is a name for `def(Int, Int) thin -> Int`, or for the same without `thin` where it is a bound.

| Where the `lambda x, y: x` stands | Compiler | Model |
| --- | --- | --- |
| an argument `g: Fold`, a parameter `[g: Fold]`, `gs.append(…)` of a `List[Fold]` | `typeMismatch` | accepted |
| a field of type `Fold`, through the initializer of the struct | `noMatchingInit` | accepted |
| an argument `g: F` with `F: Fold`, or `g: Some[Fold]` | `typeMismatch` | accepted |
| the default value of `g: F` with `F: Fold` | `invalidType` | accepted |
| `F: Both`, where `comptime Both = Fold & ImplicitlyCopyable` | `typeMismatch` | accepted |
| `F: Fold & ImplicitlyCopyable` | accepted | accepted |
| `var g: Fold`, `-> Fold`, `List[Fold]`, the default value of `g: Fold` | accepted | accepted |
| anywhere, when the `lambda` has its types | accepted | accepted |
