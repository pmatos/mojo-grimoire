# Hidden cells and the positions of releases

The induction planned for #38, stopped by the ruling of 2026-12-07
(ADR-2026-12-07-0953), compares the source check of an expression with
the check of its explicit form, under one program
([program-swap.md](program-swap.md)). Elaboration makes the explicit
form in two passes, and the induction follows them.

The first pass names the temporaries that a returned reference may point
into. The statement declares a hidden cell for each (`isTempName`), the
expression fills it (`Expr.temp`), and a `drop` after the statement ends
it. Only this pass adds bindings. A source state and an explicit state
correspond (`TypeCleanup.Erased`) when they agree on every field but the
variables, and the variables, with the hidden cells left out, have the
same names, declared types and access modes, position by position.
Records of initialization may differ. The relation composes with
`TypeCleanup.Same` on both sides (`Erased.step`). It gives every source
binding its declaration in the explicit state (`Erased.extends`), and a
source name the same declaration back (`Erased.back`). It keeps a destructible
place destructible (`Erased.legal`).
Declaring a statement's cells keeps it (`Erased.declare`). In a quiet
state, filling a visible owned cell with a value of its declared type
keeps the shape (`fill_cell`), and so does the whole filled-cell arm once
its value is accepted (`temp_step`). A cell is itself destructible
(`cell_legal`).

The second pass wraps operations in releases (`Expr.withDrops`) and adds
no binding, so `Same` is enough for it. `TypeCleanup.Wraps e e'` says
exactly where it may put them: around each call, method call, operator,
list literal other than one of `Int`s, `List[u](…)` and explicit copy,
with any schedule, and in a
second wrapper around an index or the right operand of `and` and `or`.
Places, transfers, literals and filled cells keep their form.
`elabExpr_wraps` shows that the actual pass gives such a wrapping of any
expression free of releases. For a source expression, `elaborated_wraps`
shows that the second pass wraps what the first gives; it is not a
wrapping of the source itself, since the first pass adds cells. The induction over the second
pass therefore needs no liveness: its hypotheses are about the places
that the wrappers release, not about how elaboration chose them. Its
statement and its first steps are in [second-pass.md](second-pass.md).

An inventory of every place where the check dispatches on the form of an
operand found one counterexample in its lane. `recheckLiterals`
(`Check/Change.lean`) lets a literal argument read a place that a later
operand transfers, `q^`, since the literal is built first. When `q^` is
the origin argument of a call that returns a reference, the explicit form
moves it into a hidden cell, `temp x (q^)`, and the recheck missed it:
`print(len(pick([b[0]], b^)))` passed `checkSource` and failed
`checkElaborated` with `uninitializedUse`, for a `ref` or `read` origin
parameter and for a method. The pinned compiler accepts all three and
prints `2`. `recheckLiterals` now also reads a transfer inside a hidden
cell. Source programs hold no hidden cell, so source verdicts do not
change. The guards are in `MojoGrimoireTest/Check/HiddenCells.lean`, with
four programs that fill a cell next to a release. The inventory's other
mismatch, a call that returns a reference wrapped in releases under `ref`
or `return`, is the known `refTarget` case of step 2.
