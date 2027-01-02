# D-0038 in detail: a `where` clause that is lost when the function is passed on

[The D-0038 ruling](decision-log.md#d-0038-a-where-clause-that-is-lost-when-the-function-is-passed-on-provisional)
lands before the change of the model that follows it, which lists the programs.

## Summary

- Date: 2026-12-30, written down on 2027-01-02
- Mojo release and commit: nightly 1.4.0.dev2026121305 (`bc7fccf2`)
- Programs: `fw_nonthin_claimed_broken`, `fw_nonthin_claimed_message`, `fw_nonthin_claimed_type`,
  `fw_nonthin_given_claimed` and `fw_nonthin_plain_false` of [lambda-forms-types](../../tests/sweep/lambda-forms-types/README.md),
  and `fw_claimed_by_name` of [lambda-forms](../../tests/sweep/lambda-forms/README.md).
- Compiler: accepts a function with a `where` for a bound that is a function type, and
  never checks the clause. `f[0](3)` runs a function that asks for `w > 0`.
- Model: rejects the call that gives the function with `typeMismatch`, unless each
  clause of the function follows from what the function type says.
- Classification: compiler bug, [ruled by the human](https://github.com/pmatos/mojo-grimoire/issues/2504)
  on 2026-12-30 (#2504), provisional.
- Decision and rationale: the compiler's own rule for a `thin` type of the same
  text rejects the function. The manual says that a function whose own clause demands more than
  the type's does not satisfy the type. With `where conforms_to(T, Named)` and a type
  that does not conform, the accepted program fails with an internal message.
- Upstream report: [draft](compiler-bugs/issue-2504-dropped-where.json) awaiting the human.

## The programs

`app` takes `f: F` with the bound `F: def[w: Int](Int) -> Int`, or `F: def(Int) -> Int` where the function has no
brackets. A bound cannot have a `where` of its own.

| Clause of the function | Compiler, bound | Compiler, `thin` type | Model, bound |
| --- | --- | --- | --- |
| `where w > 0`, called with 0 or with 2 | accepted | `typeMismatch` | `typeMismatch` |
| `where conforms_to(T, Named)` | accepted | `typeMismatch` | `typeMismatch` |
| `where 1 < 0`, no brackets | accepted | `typeMismatch` | `typeMismatch` |
| `where True`, `where 1 > 0` | accepted | accepted | accepted |

So a call is rejected also where each later use would meet the clause, `f[2](3)`, as it is for the `thin` type: the
body of `app` may not use what its bound does not promise.
