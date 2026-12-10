# References

Issue #37 widens the proved fragment to references, and with the rest of
epic #30 to the whole language. The work lands as a sequence of PRs, planned
on #37. This page records what each PR proves.

## Step 1: references point into their origins

The checker gives each `ref` binding its origins, the places it may point
into, and checks initialization, invalidation and exclusivity against them.
The run binds it to one reference, a location and a path. Every later step
needs the two to agree. Step 1 states the agreement (`RefFrame`), proves
that it holds where a function starts, that a `ref` binding to a variable or
its fields keeps it, and that one to any other place keeps it once checking
its indices keeps the variables, and proves what it gives: where a located place lies, for every place of the
language, at every fuel and from every machine. That the other statements
keep it is left to the steps that admit them: step 2 for assignments,
calls and the rest of its fragment. Step 1 admits no new program: the
fragments and their theorems are unchanged.

- **What lies at a place** (`At`, module `RefPlaces`). A reference lies at a
  place when it starts from the binding of the place's variable and takes a
  step for each field, and for each index a step to an element or none.
  The value of an index decides which element. The one element of an
  `Int` is the `Int` (#127), so its index takes no step at run time. `At`
  does not depend on the store, so it does not say which indices take a
  step.
- **Every located reference lies at its place** (`placeRef_at`), whatever
  its indices run.
- **The agreement** (`RefFrame`, module `RefOrigins`) has two parts. In it, a
  reference is a variable bound with `ref`; a `ref` or `mut` parameter is
  not one, and an origin may be such a parameter.
  - each origin starts from a variable in scope that is no reference
    (`Rooted`, module `Check/RefFacts`);
  - each reference that may not point into a temporary is bound, in the
    run, to a reference that lies at one of its origins.
- **It holds where a function starts** (`RefFrame.start`), where no
  variable is a reference.
- **The main result** (`placeRef_origins`): under the agreement, locating a
  place gives a reference that lies at one of the places that
  `resolvePlace` gives for it. The place may be reached through any chain
  of references, unless one may point into a temporary.
- **A binding keeps the agreement** (`refDecl_frame`), when checking the
  indices of its place keeps the names, types and access of the variables.
  A place of fields alone has no index, so the condition holds
  (`refFields_frame`).
- **What the checker does** is stated beside it, in `Check/RefFacts`
  (#527): what an accepted `ref` binding to a place adds to
  the state (`refPlace_ok`), and that a read through a reference needs it
  valid and its origins initialized, where the checker validates ownership:
  in reachable code, in the flow phase (`readAlias_ok`).

### What the agreement does not say

- **It does not say that a value is there.** The compiler and the model
  accept `ref r = xs[2]` followed by `xs.pop()`, as long as `r` is not used
  again, and the path of `r` then names no element. So no invariant may
  claim that every reference in scope resolves. The claim holds only for a
  reference that the checker has not recorded as invalidated and whose
  origins are initialized, which is what `readAlias_ok` gives at a read in
  reachable code. In code after a `return` the checker checks neither, and
  the run never gets there.
- **It leaves out references that may point into a temporary.** Their
  origins leave the temporary out (#80), so where they point needs the
  hidden variables of elaboration. A later step of #37 covers them.
- **It says nothing of two references being apart, nor that a reference
  reaches an element rather than its list.** Both need the types of the
  values on the way, since the checker compares shapes. The checker never
  binds a reference through the element of an `Int` (`escapingReference`),
  so step 5 can strengthen `At` for the places it binds.

### Tests

`MojoGrimoireTest/Soundness/RefOrigins.lean` derives the agreement for
`ref r = x` followed by `ref q = r`, and pins four programs whose outcomes
are the reference compiler's: a chain of references changed through a `mut`
argument, an index read once, when its reference is bound, a reference left
unused after `pop`, and the same reference used after `pop`, which is
rejected.

## Step 2 groundwork

`Check/RefReads` characterizes an accepted read of a variable bound with
`ref`. Reading the variable by reference or as a copy gives its declared
type and preserves the validation state. In reachable code during flow
checking, the reference is valid and each of its origins is initialized.
The feature PR of step 2 (`RefFunctions`) is to use these facts for `Int`
and `Bool` in the variable case of its expression induction.

`RefScope` proves that leaving a scope keeps the agreement on references.
Leaving a scope drops its variables, the newest, on both sides. `Rooted`
says that the origins of a reference start from variables in scope, and not
that those variables outlive the reference.

- **The positional condition** (`PositionalRooted`): the origins of each
  reference start from variables declared before it that are no references.
  It holds where a function starts (`start`), and its constructor `cons` is
  the case of a new variable. It does not depend on which parts are
  initialized (`aligned`), and dropping the newest variables keeps it
  (`drop`). With distinct names it gives `Rooted` (`rooted`).
- **Leaving a scope** (`RefFrame.exit_positional`): under the positional
  condition and with distinct names on both sides, the variables that stay
  agree on their references, when both sides still name the same variables.

It admits no new program. The shared frame carries the positional
condition, and `ScalarFrame.exit` uses `RefFrame.exit_positional`.
`RefScope` therefore does not import `ScalarFrame`.

`RefScalars` proves what the run does for reads and writes through a
reference to an `Int` or a `Bool` variable `y`. The reference is bound to
`y`'s own reference (`At.var_ref`), so the two share `y`'s cell.

- **A read loads `y`'s cell** (`readRefVar`): when the cell holds a scalar
  of the type `t` where `y` names it, the read gives it as a value, an
  operand and a result of `t`, and changes nothing.
- **A write reads first** (`assignRef_eq`): `r = e` reads the referent,
  then evaluates `e`, then locates `r`. So the referent must be initialized
  on entry, even though `e` gives it a new value. The compiler rejects such
  a write to a variable that has no value yet, with "use of uninitialized
  value". #662 lets the binding itself form without a value, so the
  restated frame (`37-2-frame`) records where `r` points, not that `y`
  holds a value, and initialization is recovered at each use: with
  `checkedAliasVar` for reads and `checkArg_refMut` for `mut` arguments.
  For `r = e`, `checkAssign_refVar` gives `y` initialized only after `e`
  is checked; `refAssign_entry` carries it back to entry, under premises
  that step 2 discharges (below).
- **A write overwrites `y`'s cell** (`execRefAssign`): with a scalar of the
  same type, in the store that `e` left. `e` may change the cell first,
  through a call that is passed `y` `mut`: `r = set(x) + r` prints `8 8`
  when `set` stores 7 in `x` and returns 1.
- The write is stated for a reference at the root of a cell, the only kind
  an `Int` or a `Bool` variable has in this fragment. A reference into a
  part of a cell waits for #34 step 3 and #37 step 4.

The facts are stated over the bindings of the run and a cell of its store,
not over `ScalarFrame`, so the frame restatement (`37-2-frame`) did not
change them. The feature PR (`RefFunctions`) uses them. They
admit no new program. `MojoGrimoireTest/Soundness/RefScalars.lean` feeds
them the binding that running `ref r = x` gives (`execRef_var`), and pins
three programs with the reference compiler's outcomes.

`Check/RefWrites` and `Check/RefPassing` prove what the checker requires
and records when `r`, bound with `ref` to an `Int` or a `Bool` variable
`y`, is changed: by `r = e`, or passed `mut` to a call.

- **`r` may be `y` only** (`resolvePlace_refVar`).
- **The reference may be changed through.** An accepted `r = e` and an
  accepted `mut` argument `r` both require it (`requireMutable_alias`).
  The tests pin that a reference to a `ref` parameter is not one: both
  forms are rejected, on both sides.
- **The change is recorded on `y`, as a whole** (`changePlace_refVar`).
  When every reference in scope points into whole variables
  (`VarOrigins`), as in step 2's fragment, the change invalidates no
  reference: a second reference `q` to `y` stays valid.
- **`y` is initialized where ownership is validated.** A `mut` argument
  `r` reads `r` before the call (`checkArg_refMut`). `r = e` reads `r`
  after it records the change (`checkAssign_refVar`), so `y` is found
  initialized in the state that checking `e` leaves. The run reads `y`
  before it evaluates `e` (`assignRef_eq`). `refAssign_entry` (step 2,
  below) closes the gap under its premises: checking `e` and the
  construction only read the state, every reference in scope points into
  a whole variable, and `e` is checked as a value and is no list literal of
  an unknown element type nor a wrong `Int` literal. A test pins one
  program that would open it: `r = set(x)`, where `set` takes `x` `mut`, is rejected on both
  sides when `x` has no value.
- **Locations passed `mut` are apart.** `r` is passed as the location `y`
  (`passedPlace_refVar`). A location passed `mut` that the exclusivity
  check accepts clashes with no other location of the call
  (`checkExclusive_apart`). So the exclusivity check rejects the locations
  of `two(x, r)` with `r` bound to `x` (`checkExclusive_refVar_origin`),
  and of `two(r, q)` with both bound to `x` (`checkExclusive_same`).
  These facts are about the parts of a call: the location of each
  argument (`locationArgs_mutVar`), its check, the check of exclusivity
  and the change recorded. The writes PR of step 2 composes them over
  the whole call.

They admit no new program. `refAssign_entry` uses `checkAssign_refVar`;
the reads and writes PRs of step 2 (`37-2-grammar`) are to use the rest.
`MojoGrimoireTest/Check/RefWrites.lean` feeds them the state that `var x:
Int = 1` and `ref r = x` leave, and pins fifteen programs with the
reference compiler's outcomes.

## Step 2: the shared frame restated

`ScalarFrame` admits shared cells (`37-2-frame`). It admits no new program
and changes no pinned statement.

- **Apart cells** (`CellsApart`, `ParamsApart`): the cells of two
  variables of different names, neither a reference, overlap
  (`Overlaps`: one cell, one path a prefix of the other's) only when both
  are `read`. Two `read` parameters may share a cell; a variable that may
  change shares its cell with no other variable that is no reference
  (`apart_root`).
- **References** (`RefBinding`, `refs`, `positional`): a variable that is
  not owned, `read` or `mut` is a reference bound with `ref`, whose binding
  is not owned and writes through. The frame carries `RefFrame` and
  `PositionalRooted`, and `cells` covers only the other variables, so a
  reference's referent need not hold a value.
- **Readers and writers**: each read of a variable or a list in the
  typing (`ScalarTypedAs`, `ListReceiver`) records that the variable is no
  reference. A write needs a variable that may change: an assignment's
  target is owned or `mut`, a list that is changed is owned
  (`ScalarCell.list_owned`), and a call passes `mut` only variables that
  may change (`MutChangeable`, `requireMutableVar`).
- **Cleanup** (`CleanupBindings`, `Owners`, `Borrowed`): references are
  left out, since the function does not own them.

`MojoGrimoireTest/Soundness/SharedFrame.lean` shows the conditions are not
vacuous: a frame holds with `r` and `x` in one cell and two `read`
parameters in another (`shared`), a write to `x` keeps it
(`writeShared`), and two `read` parameters may share a cell where a call
binds them (`readParamsShare`). Binding `ref r = y` keeps any frame,
whether or not `y` holds a value (`ScalarFrame.pushRef`).

**Initialization on entry to `r = e`** (`refAssign_entry`): an accepted
`r = e`, with `r` bound to `y`, records changes only and gives `e` the
declared type of `r`, and, where ownership is validated, finds `y`
initialized in the state it starts from. It needs checking `e` and the construction to
only read the state, every reference in scope to point into a whole
variable (`VarOrigins`), and `e` to be checked as a value and be no list
literal of an unknown element type nor a wrong `Int` literal. It composes
`checkAssign_refVar` with the check of `e`.
`MojoGrimoireTest/Soundness/RefAssignEntry.lean` meets its premises for
`r = 2` after `var x: Int = 1` and `ref r = x`, and checks that the
assignment is accepted.

Not done here:

- **Paths.** `ParamCells.cells`, `Borrowed` and `CleanupBindings.borrowed`
  still bind a variable at the root of its cell, as `varBinding` does.
  A path there needs a path in `ScalarFrame.cells` and in every root read
  and write. It waits for #34 step 2c.

## Step 2: the shared grammar binds references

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
  read or change (`PlainVar`), which the typing records
  (`ScalarTypedAs.plainVar`); `invalidatedBy_scalar` gave way to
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
  references in scope, since `LocalVars` admits them. A right-hand side
  that reads a reference, such as `r = r + 1` or `r = set(x) + r`, needs
  the expression check of the reads PR (`checkedAliasVar`).

`MojoGrimoireTest/Soundness/RefBindings.lean` pins five programs with the
reference compiler's outcomes: bindings to a local, a chain, a variable
with no value yet, in an `if` and in a `while`, and to a `mut` parameter,
all covered by `runOpFunctions`; a binding to an `Int` passed by value,
in the grammar but rejected on both sides; and a read through a reference
and a reference to a list, accepted and outside the grammar.

The next two PRs of `37-2-grammar`:

- **Reads**: a read through a reference to an `Int` or a `Bool`, in every
  operand, and as a `read` or `var` argument (`checkedAliasVar`,
  `readRefVar`).
- **Writes and `mut` passing**: `r = e` (`refAssign_scalar`, widened to
  a right-hand side that reads references, and `execRefAssign`), with the
  cell of the root written, and `bump(r)` (`checkArg_refMut`,
  `passedPlace_refVar`, `checkExclusive_apart`), with exclusivity stated
  over resolved origins rather than names.

Once the typing reads through references, `ScalarTypedAs.plainVar` no
longer holds, and `sigCallReads` gets the plainness of the variables it
passes `mut` (`PlainVar`) from the grammar instead: no operand names a
reference, and `LocalVars.access` holds of every other variable. When
`bump(r)` is admitted, `scalarLocationArgs` resolves a reference passed
`mut` to its root (`passedPlace_refVar`).
