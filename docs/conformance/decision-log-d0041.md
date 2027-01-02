# D-0041 in detail: a function bounded by a `comptime` name given for a function type

[The D-0041 ruling](decision-log.md#d-0041-a-function-bounded-by-a-comptime-name-given-for-a-function-type-provisional)
lands before the change of the model that follows it, which lists the programs.

## Summary

- Date: 2026-12-30, written down on 2027-01-02
- Mojo release and commit: nightly 1.4.0.dev2026121305 (`bc7fccf2`)
- Programs: `fp_bound_named`, `fp_bound_named_both`, `fp_bound_named_single` and
  `fp_bound_named_thin` of [lambda-forms-types](../../tests/sweep/lambda-forms-types/README.md).
- Compiler: rejects a function whose parameter has a bound written as a `comptime` name
  for a function type with the same traits, as a bound and as a `thin` type, and even when the
  type uses the same name.
- Model: accepts it.
- Classification: compiler bug, [ruled by the human](https://github.com/pmatos/mojo-grimoire/issues/2504)
  on 2026-12-30 (#2504), provisional.
- Decision and rationale: a `comptime` name stands for its value everywhere
  else. The same name in the function type is fine, and so is a name for the type of a value,
  `comptime I = Int`. A function type that writes `T: Shown` cannot be met by the function that
  writes the same.
- Upstream report: [draft](compiler-bugs/issue-2504-named-bound.json) awaiting the human.

## The programs

| Bound in the function type | Bound in the function | Compiler | Model |
| --- | --- | --- | --- |
| `Writable & Copyable` | `WC`, a name for it | `typeMismatch` | accepted |
| `WC` | `WC` | `typeMismatch` | accepted |
| `Writable` | `W`, a name for it | `typeMismatch` | accepted |
| `WC` | `Writable & Copyable` | accepted | accepted |

The first row is the same for a bound `F` and for a `thin` type.
