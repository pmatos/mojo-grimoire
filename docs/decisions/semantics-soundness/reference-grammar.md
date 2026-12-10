# References in the shared grammar

This page continues [References](references.md). `37-2-grammar` adds
references to the shared grammar in three PRs. No pinned statement
changes, and no pinned fragment admits references until `RefFunctions`
(`37-2-feature`). The internal fragment `OpFunctions` does, so
`runOpFunctions` covers the bodies each PR admits.

## Bindings

The first PR admits `ref r = y`, and `runOpFunctions` covers a body that
binds references.

- **The grammar** (`opStmt`): a function's references are the names its
  `ref` bindings declare (`refNames`). `ref r = y` binds one of them to a
  variable `y` that is neither a list variable nor a struct parameter, so
  a scalar local, a scalar parameter or an earlier reference. No
  parameter or declaration binds a reference name. In this PR no
  operand named one (`opListUses`) and no assignment assigned one; the
  reads PR (below) admits reads, and the third admits writes and `mut`
  passing.
- **The frame of the checker** (`LocalVars`, `RefLocal`): a variable is
  either as before, and named by no reference name, or a reference of the
  function, an `Int` or a `Bool` whose only origin is a whole variable and
  which may point into no temporary. So every frame of the fragment has
  `VarOrigins` (`LocalVars.varOrigins`). The lemmas that needed every
  variable to be `ScalarAccess` now need it only of the variable they
  read or change (`PlainVar`), which the typing recorded until the reads
  PR (below); `invalidatedBy_scalar` gave way to
  `invalidatedBy_varOrigins`. Loop heads compare whole frames, references
  included (`eqVarsOfBeq`).
- **The binding** (`checkedRefDeclStmt`): the checker adds `r` as a
  reference into the variable that `y` resolves to (`refVar_check`), and
  the run binds `r` where `y`'s binding points (`RunsStmt.refVar`). A
  chain resolves to its root, so `ref q = r` after `ref r = x` points
  into `x`. `ScalarFrame.pushRef` replaces the test of the same name and
  generalizes it to chains. A reference shares the cell of its root, so
  `Confined` now lets a variable added by a run live in the cell of one
  of the starting variables.
- **Elaboration** leaves such a program as it is: the temporary naming,
  the elaboration of statements and the scope of types each have a case
  for `ref r = y` (`ListElab`, `ListLocalTypes.scopeAfter`).
- **The premises of `refAssign_entry`.** `VarOrigins` holds of every
  frame of the fragment (`LocalVars.varOrigins`). The check of `e` only
  reads the state when `e` is a scalar expression of the grammar that
  names no reference (`refAssign_scalar`): `checkedScalarExpr` works with
  references in scope, since `LocalVars` admits them. The reads PR
  widens it to a right-hand side that reads a reference, such as
  `r = r + 1` or `r = set(x) + r`.

`MojoGrimoireTest/Soundness/RefBindings.lean` pins five programs with the
reference compiler's outcomes: bindings to a local, a chain, a variable
with no value yet, in an `if` and in a `while`, and to a `mut` parameter,
all covered by `runOpFunctions`; a binding to an `Int` passed by value,
in the grammar but rejected on both sides; a read through a reference,
outside the grammar until the reads PR and covered since; and a
reference to a list, accepted and outside the grammar.

## Reads

The second PR admits a read through a reference to an `Int` or a `Bool`
wherever a scalar variable may be read: printed, in an operator, an
initializer, a condition or an index, as a `read` or `var` argument, as
a statement of its own, returned, and as the argument of the standard
library's `len`.

- **The grammar** (`opListUses`): an operand may be a variable that a
  reference name names. A reference passed `mut` was still excluded
  (`opNoRefMut`, `NoMutableRef`) until the writes PR. The plan
  kept the argument of the standard library's `len` free of references
  too, but no proof needs that: `len(r)` is typed as `len` of an `Int`
  (`ScalarTypedAs.len` of `refVar`) and validated and run like any
  scalar argument of `len` (`lenOperand`, `evalTyped`), so the grammar
  admits it.
- **The typing** (`ScalarTypedAs.refVar`): a reference of the function,
  an `Int` or a `Bool` whose only origin is the whole variable `y`, has
  its declared type; under `strict`, `y` is initialized. So a typed
  operand may now be a reference, and `ScalarTypedAs.plainVar` is gone.
  A call instead recorded that each variable it passes `mut` is plain
  (`ScalarTypedAs.call`, field `plainMut`), which `sigCallReads` got
  from the grammar (`NoMutableRef.plain`) and `ArgsRun` carried to the
  run of the arguments, until the writes PR. `PlainVar` moved to
  `ScalarTyping` with it.
- **The check** (`variableUse`, `checkedPlaceExprStmt`,
  `checkedReturnValue`): a read of `r` finds `y` initialized where
  ownership is validated (`checkedAliasVar`), and `return r` copies the
  value without a move.
- **The frame** (`PositionalRooted`, `RefRead`): the positional condition
  now also says that a reference into a whole variable has that
  variable's type (`typed`, `rootTy`), which `ScalarFrame.pushRef` gets
  from `refOrigin` and `RunsStmt.refVar` checks. In a frame, a reference
  is bound at `y`'s reference (`ScalarFrame.refRoot`), `y`'s cell holds a
  scalar of the type of `r` where `y` is initialized
  (`ScalarFrame.refCell`), and the read gives it (`refVarRuns`, from
  `readRefVar`). The read is delayed like that of any variable, so a
  later argument that changes `y` is seen: `set(x) + r` and `r + set(x)`
  both give 8 when `set` stores 7 in `x` and returns 1.
- **Arguments**: a read or `var` `Int` parameter is passed by value, so a
  reference passed `read` adds no location, and `mix(r, x)`, with `x`
  passed `mut`, is accepted and runs.
- **The premises of `refAssign_entry`** now hold for every right-hand
  side of the grammar, reads through references included
  (`refAssign_scalar`).

`MojoGrimoireTest/Soundness/RefReads.lean` pins ten programs with the
reference compiler's outcomes: reads in every position, a chain, list
operands and indices, nested scopes, a read before and after a call that
changes the variable, a reference and its root passed together,
`x = r + 1` and `len(r)`, all covered by `runOpFunctions`; a read of a
reference to a variable with no value, in the grammar but rejected on
both sides; and `set(r)` with `set` taking `mut`, accepted and outside
the grammar until the writes PR and covered since.

## Writes and `mut` passing

The third PR admits a write through a reference, `r = e`, with `e` a
scalar operand of the grammar, and a reference passed to a `mut`
parameter, `bump(r)`. `runOpFunctions` covers both.

- **The grammar** (`opStmt`, `opListUses`): `r = e` is an assignment of
  a scalar operand to a reference name; a reference is still assigned no
  list literal and no `pop`, so `r = xs.pop()` stays outside. A call may
  pass a reference `mut`: `opNoRefMut`, `NoMutableRef`, `namesRef` and
  `opListUses_call_nil` are gone.
- **The variable a name reaches** (`varRoot`): itself, or the variable
  that a reference into a whole variable points into. The typing of a
  call (`ScalarTypedAs.call`) and `ArgsRun` now record that the variables
  passed `mut` reach pairwise distinct variables, in place of
  distinctness of the names and of `plainMut`.
- **A reference that may be changed through has a root that may
  change.** The frame needed this so that the cell a reference passes
  `mut` is apart from every other (`apart_root`), and it was missing: the
  positional condition gained a field (`PositionalRooted.cons`,
  `mutable`), read back by `PositionalRooted.rootMutable`.
  `ScalarFrame.pushRef` and `RunsStmt.refVar` take it as a premise, and
  `checkedRefDeclStmt` gets it from the check: an accepted `ref r = y`
  gives a reference that may be changed through exactly when `y` may
  (`refVar_mutable`, `canChangeIn`), proved in `Soundness/` without
  changing `Check/`.
- **The check of a call** (`scalarLocationArgs`, `changeVarReads`,
  `sigCallReads`, and `ScalarExclusive`): a reference passed `mut` is
  located at its root (`passedPlace_refVar`, `mutLoc`), exclusivity is
  stated over the variables the arguments reach (`exclusiveGo`,
  `exclusiveMut`, split out of `ScalarMutCheck` for the size budget), and
  the change is recorded on the root (`changePlace_refVar`), invalidating
  nothing. These need every variable to be no reference or a reference
  into a whole variable: `VarShape` and `LocalVars.shape` moved from
  `RefPush` and `RefDeclCheck` into `ScalarCheck` to state it
  (`VarShape.aliasOf`).
- **The run of a call** (`prepareArg_scalar`, `mutNames_root`,
  `argLocs_nodup`): a reference passed `mut` passes the cell of its root
  (`ScalarFrame.refCell`), and the cells passed `mut` are pairwise
  distinct because the roots are. `At.var_ref`, `ScalarFrame.refRoot` and
  `ScalarFrame.refCell` moved to `RefRoot`, before `ScalarArgs`.
- **The write** (`RefWrite`): the run of `r = e` keeps the variables and
  overwrites the root's cell (`RunsStmt.refAssign`, from `execRefAssign`
  and `Overwrites.setCell`); the check records a change only and finds
  the root initialized (`refAssign_scalar`), so `checkedRefAssignStmt`
  carries the statement induction (`checkedStmtRun`) through it. The
  effect of a write through a reference is no write of a tracked
  variable: `scalarWrites` now takes the function's references `R` and
  does not count `r = e` for `r ∈ R` (`ScalarChanges.assignVar`), since a
  reference's checker state has nothing to mark full.

Where it departs from the plan: `checkArg_refMut` and
`checkExclusive_apart` are not needed. The `mut` branch of the check of
an argument was already generic over references (`variableUse`,
`requireMutableVar`), and exclusivity comes from the check's own
rejection of clashing shapes, as for variables. Both lemmas stay in
`Check/RefPassing`, which this PR does not change; `checkArg_refMut` is
now used nowhere, and `checkExclusive_apart` only by
`checkExclusive_refVar_origin` and `checkExclusive_same` in the same
module. The parameter `R` of `opListUses` no longer changes what it
admits; it stays so that this PR does not touch every user of the
grammar, the list fragments' included.

`MojoGrimoireTest/Soundness/RefWrites.lean` pins seven programs with the
reference compiler's outcomes: writes from a constant, from the
reference itself and from a call that changes the root first, a
reference passed `mut`, `set(r)`, a write through a chain, a write in an
`if` and in a `while`, a reference to a `mut` parameter written and
passed on, and a reference passed `mut` after its root passed `read`,
all covered by `runOpFunctions`; a reference and its root passed to two
`mut` parameters, two references to one variable passed so, and a write
through a reference to a variable with no value, in the grammar and
rejected on both sides; and `r = xs.pop()`, accepted and outside the
grammar. `RefReads.lean`'s `set(r)` is now covered.
