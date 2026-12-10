# References in the shared grammar

This page continues [References](references.md). `37-2-grammar` adds
references to the shared grammar in three PRs. No pinned statement
changes, and no pinned fragment admits references until `RefFunctions`
(`37-2-feature`). The internal fragment `OpFunctions` does, so
`runOpFunctions` covers the bodies each PR admits.

## Bindings

`37-2-grammar` adds `ref r = y` to the shared grammar, in three PRs. The
first, binding, changes no pinned statement and admits no program into a
pinned fragment: no pinned fragment admits references until
`RefFunctions` (`37-2-feature`). The internal fragment `OpFunctions`
does, so `runOpFunctions` covers a body that binds references.

- **The grammar** (`opStmt`): a function's references are the names its
  `ref` bindings declare (`refNames`). `ref r = y` binds one of them to a
  variable `y` that is neither a list variable nor a struct parameter, so
  a scalar local, a scalar parameter or an earlier reference. No
  parameter, declaration or assignment binds a reference name, and no
  operand names one (`opListUses`), so reads, writes and `mut` passing
  through a reference wait for the next two PRs.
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
a statement of its own, and returned.

- **The grammar** (`opListUses`): an operand may be a variable that a
  reference name names. Two uses still exclude one: a reference passed
  `mut` (`opNoRefMut`, `NoMutableRef`), which waits for the writes PR,
  and the argument of the standard library's `len`, which the plan of
  `37-2-grammar` keeps free of references. That condition guards the
  whole call rather than one branch, so that `len(r)` does not come in
  as a general call (`opListUses_call`). Admitting `len(r)` needs a
  typing of the standard library's `len` of a reference and its run;
  no PR of `37-2-grammar` schedules it.
- **The typing** (`ScalarTypedAs.refVar`): a reference of the function,
  an `Int` or a `Bool` whose only origin is the whole variable `y`, has
  its declared type; under `strict`, `y` is initialized. So a typed
  operand may now be a reference, and `ScalarTypedAs.plainVar` is gone.
  A call instead records that each variable it passes `mut` is plain
  (`ScalarTypedAs.call`, field `plainMut`), which `sigCallReads` gets
  from the grammar (`NoMutableRef.plain`) and `ArgsRun` carries to the
  run of the arguments. `PlainVar` moved to `ScalarTyping` with it.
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
changes the variable, a reference and its root passed together, and
`x = r + 1`, all covered by `runOpFunctions`; a read of a reference to a
variable with no value, in the grammar but rejected on both sides; and
`len(r)` and `set(r)` with `set` taking `mut`, accepted and outside the
grammar.

## Writes and `mut` passing

The third PR is to admit `r = e` (`refAssign_scalar` and `execRefAssign`),
with the cell of the root written, and `bump(r)` (`checkArg_refMut`,
`passedPlace_refVar`, `checkExclusive_apart`), with exclusivity stated
over resolved origins rather than names. `scalarLocationArgs` is then to
resolve a reference passed `mut` to its root (`passedPlace_refVar`), and
`plainMut` to give way to a fact about that root.
