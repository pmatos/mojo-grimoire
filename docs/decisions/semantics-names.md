# Current decisions: when a name's declaration is checked

This page continues [semantics.md](semantics.md) with names and the
declarations they lead to (#1597). The rule and its probes are in
[tests/sweep/names](../../tests/sweep/names/README.md),
[names-order](../../tests/sweep/names-order/README.md) and
[names-values](../../tests/sweep/names-values/README.md).

## The first error is chosen after the rejection

The rule says that a declaration is checked where something first needs it,
only as far as that use needs it, and otherwise at its own turn. The model
keeps its [type phase](semantics-error-order-types.md) (`checkTypes`), which
decides whether a program is accepted. Only when it rejects does
`MojoGrimoire.Check.resolveProgram` go through the declarations again in the
order of the rule, and the first error that it meets is the one reported
(`checkDecls`). If it meets none, the error of the type phase stands.

The alternative was to replace the type phase by the new order. Its order is
part of the statement of soundness and of the tests of many features, and what
is accepted does not depend on the order. So the new order has a module of its
own, and an accepted program pays nothing for it.

## What a use needs

`MojoGrimoire.Check.Need` lists the needs of each statement of a body, from
the types that inference gave its variables. A need is a name, a written type,
what a struct holds, or a member. Probes made for this step settled what the
rule left open:

- a value that a call returns needs nothing of its struct where it is stored,
  passed or thrown away with `_ =`, but it does as a statement alone;
- an argument needs what its struct holds only when a `var` parameter takes a
  copy or when it is converted: `g(s^)` does not, though `var t = s^` does;
- an element of a list or a tuple needs it always, and so do `len(xs)` and
  `xs[0]` of a list `xs` of that struct;
- a `List[S]` as a parameter needs what `S` holds only when the parameter is
  read, not when it is `var`, `mut`, `ref` or `out`;
- whether a struct meets its traits is asked after the bodies of all methods,
  not after its own members. An unmet `Comparable` is one of these.

A body that has an error is checked again, cut after its first statements, to
find the statement with the error by halving. So the needs of the statements
before it come first, then its own, then the error.

## Known differences

- A struct reached through a list in a field of another struct is resolved by
  the older order (`resolveRoot`), which looks at an `Optional` or a tuple in
  its initializers after its fields.
- A call that gives no value, stored in an `Optional`, is not among the needs.
