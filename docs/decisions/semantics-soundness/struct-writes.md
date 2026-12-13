# Mutable struct parameters and field writes

This continues [the struct soundness proof](structs.md) for #34.

## Step 3a, part 1 — writing through a borrow

`WholeValue.writeField` proves that `writeRef` succeeds at a declared
field path through a struct borrow. The borrow can start anywhere in a
struct cell. Only its part needs to be whole. `FieldWrite` records the
exact update to that part, the whole result, the struct at the cell root
and `Spares` for all parts disjoint from the destination. When a caller
passes `p.left` as `q`, `FieldWrite.enclosing` turns a write to `q.a`
into a write to `p.left.a` if `p` was whole.

`assignStructField` applies the result to assignment through a parameter.
The right-hand side may change the store. Its result must be whole at
the declared type and the borrow must still be whole after evaluation.
In a program without destructors, destroying the old field after the
write changes no further cell.

`MojoGrimoireTest/Soundness/StructWrite.lean` applies the proof twice to
a pair with a blank sibling outside the borrow. Source tests agree with
the pin on `6 12 13 4` for disjoint mutable arguments and `4 20 13 4`
when a nested pair is forwarded and assigned through. Both reject
borrowing one field twice mutably or passing a temporary struct to a
mutable parameter.

## Step 3a, part 2 — field effects at return

`OverwritesAt` and `ConfinedTo` take a list of permitted references.
A binding alone cannot distinguish a read-only parameter from a mutable
one. `Overwrites` and `Confined` use the empty list, so initializer
expressions still preserve the receiver and calls preserve struct
temporaries exactly.

`FieldWrite.overwrites` establishes this relation for one write.
`ConfinedTo.overwrites_bound` carries it back to the caller. In an
accepted program every whole part keeps its type. Disjoint paths
keep their contents. The same test file composes sibling writes,
replaces a nested pair, transports a delayed operand and a forwarded
borrow, and rules out the wrong sibling as authorization.

## Step 3a, part 3 — binding disjoint fields

`ArgAt`, `ParamCellsAt` and `ScalarFrameAt` take a `parts` flag.
`ParamCells` and `ScalarFrame` use the default of `ArgAt`, false.
Existing assignments to a scalar variable still rely on a root
binding. With the flag enabled, a `mut` parameter may instead borrow
a whole struct or a scalar field.
The path of a place in a struct cell must extend a caller binding.
Merely sharing its cell does not suffice.

`PlacesApart` compares the actual references, so `p.left.a` and
`p.left.b` can be passed together even though the same cell occurs
twice. Two overlapping places require two read-only parameters. In the
existing call proofs `PlacesApart.ofRoots` derives this condition from
the distinct mutable scalar cells and the argument types.

`bindParams_scalar` retains the path of a place in `BoundCell`.
`ParamCellsAt.frameOf` gives the frame at body entry. Two direct bindings
in one cell agree on ownership because an owner occupies its root and
would overlap every other binding. Cleanup can therefore skip disjoint
mutable borrows without clearing either part.

`MojoGrimoireTest/Soundness/StructWrite.lean` checks binding a whole
pair, forwarding a nested pair, cleaning up after a field write, and
binding two mutable fields of a pair beside a blank sibling. It rules
out overlapping mutable arguments, passing a temporary struct to a
mutable parameter and forwarding a sibling outside the borrow.

## Step 3a, part 4 — exclusivity of checked field arguments

`PlacesApart.ofChecked` uses successful `locationArgs` and
`checkExclusive` runs. Every argument received as a place needs a
`FieldOrigin` at its position. Other arguments can intervene.
`locationArgs_selected` keeps the two occurrences distinct even for
repeated expressions. With one caller variable, strip the common
prefix of the paths in the store and apply `checkExclusive_apart`
to the relative field shapes. With different variables, overlapping
bindings imply two read-only variables by `CellsApart`.

`checkExprAs_arguments` extracts all three checks from a successful
call with a resolved signature. Both list and field proofs use it
and `directArguments_read` for two selected borrows. Field paths and
mutable list elements share `locationArgs_direct`. All three lemmas
live in `Check/FieldPassing.lean`. The shared `checkArgs` cases live in
`Check/CallCases.lean`.

`bindCheckedFields` discharges the correspondence for direct arguments
from struct variables and borrowed scalars. A source must follow declared
fields of a variable with ordinary access. The path can be empty, so
a borrowed struct or scalar can itself be passed on. The parameters
take borrows or read scalar copies. The shared `checkedPlaces` induction
over `checkArgs` gives the type match and the root's write permission
for mutable arguments. Evaluation, loading and `bindParams_scalar` give
`ParamCellsAt true` and keep each old binding's origin.

`MojoGrimoireTest/Soundness/FieldArguments.lean` checks repeated reads,
overlapping borrows in both orders, a read-only root and mixed passing.
In `offset(q.a, q.a, q.b)` the middle argument is a copy. The two
borrows keep their common path to the pair even when the pair's
sibling is blank. The source probe prints `11 3 3 4` on the pin.

## Step 3a, part 5 — effects on return to the caller

`evalCall_fields` covers an ordinary function with no reference
result in a valid program without destructors. It assumes a successful
expression check and the direct arguments and parameter modes of part 4.
The selected ordinary function determines the signature, by the same
rule used during construction. The smaller-fuel premise `FieldBlock` is
about `execBlock`, starting from the actual parameter frame and cells.
It requires changes to struct cells to stay within the paths of mutable
parameters, on both fallthrough and explicit return.

`prepareCheckedFields` supplies both the binding proof of part 4 and
the argument stage of the full call. A fresh cell in `BoundCell` now
traces to an argument received by value. For these direct arguments
such a copy must be read-only. Thus every path in `parameterWrites`
traces to a `FieldOrigin` for a mutable argument. `fieldWrites` computes
the caller's destinations independently from the argument expressions,
parameter modes and caller bindings. This keeps the starting path even
when a variable is itself a forwarded borrow.

`runScopedBody` handles the ordinary function exit for both `opBodyRuns`
and `FieldBlock.run`. Cleanup preserves the borrowed parts, including
changes to fields. `FieldBindings.overwrites` limits updates in the
original store to the caller's mutable arguments. The cell restriction
also protects scalar roots. Within a struct cell the path restriction
preserves a read-only sibling. The caller keeps its frame after receiving
or discarding the result.

`MojoGrimoireTest/Soundness/FieldCall.lean` proves the block premise
for an assignment to a field of a mutable pair, and uses the call
theorem to preserve the read-only pair beside it and the type of a
delayed load. A nested call first copies the other pair's second field,
then forwards two mutable fields and a scalar copy. The source probe
prints `7 7 4 3 4` on the pin.

## Step 3a, part 6 — assignments and nested call statements

`FieldPermissions` relates mutable variables to their absolute
`parameterWrites` paths. `ParamCellsAt.permissions` derives it from the
parameter frame. The same paths apply to every statement in a block.
`execBlock_cons` and `execBlock_nil` sequence blocks for both the
scalar proof and the proof with borrowed parts. `execFieldStep`
transports permissions through a step that can update initialization
information but has no new bindings or early return.

`checkedFieldAssignment` uses the same successful assignment check
as a write through `self`. It obtains permission to change the base of
a direct field path and the required type of the expression. Starting
from a fully initialized variable, writing a field preserves its
initialization but can change the record of touched paths. The proof
uses `ScalarWeaker` to carry the frame across that change. The
expression is checked in ordinary value mode and can record changes
but must leave the variable records alone. Its execution may change
the store within the same permissions. `checkedFieldCopy` supplies
both premises for a scalar read through a borrowed parameter.

`checkedScalarParam` covers assignment to a mutable scalar parameter
with its entry record. This uses the same validation rule as assignment
to an initializer parameter and the same execution rule,
`assignWholePart`, as a write through a struct parameter. A scalar
borrow of a field updates that exact part, even in a cell with blank
siblings. `WholeValue.overwritePart` supplies the common store proof.

`checkedFieldCall` obtains the underlying call check from an accepted
call statement. Each mutable argument in `fieldWrites` extends the
path of a mutable variable of the caller. `evalCall_fields` uses the
callee's smaller-fuel block proof. The result can be discarded with
the same execution rule as other call statements. The caller regains
its frame with the effects restricted to the permitted struct paths.

`MojoGrimoireTest/Soundness/FieldBody.lean` proves both block premises
from program acceptance for a function that assigns
`p.left.a = p.right.b` and calls `bump(p.left.a, p.left.b)`. The callee
sets `a = 7` then `b = a`. The source probe prints `7 7 3 4` on the pin.

## Step 3a, part 7 — expressions in a borrowing frame

`evalTypedAt` is the shared induction over `ScalarTyped`. An
`EvalContext` selects the frame, field permissions and the premise on
calls at each fuel. The existing `evalTyped` specializes it to
`SafeCalls` and no field writes, as used in `runOpFunctions`. An
initializer's existing guarantee that calls cannot change the receiver
still uses this specialization.

The induction handles all expression forms, including delayed operand
loads, reads through references, lists, printing and fieldwise
construction. `CallSteps` asks for the ordinary and explicit initializer
rules only at call sites in the expression. They receive the induction
hypotheses for their arguments. Each must establish `CallRunsAt` for
`evalCall` alone. The shared proof derives result and operand evaluation
from that step, and value evaluation for scalars.
The argument contract still requires
mutable actuals to be variables.

`fieldUse` accepts a `ReadableRoot`, which can be a mutable parameter.
`checkedTypedFieldAssignment` combines the shared expression proof
with the validation and execution rule for writing a field.
`MojoGrimoireTest/Soundness/FieldBody.lean` applies it to
`p.left.a = -p.right.b` from an accepted function and concrete parameter
bindings. The test discharges the typing and call premises. The field
becomes `-4` and its siblings keep their values.

## Step 3a, part 8 — mixed field and expression arguments

`ScalarTypedIn` uses one expression derivation with two rules for
passing arguments. The scalar proof and the explicit initializer
argument checks use `CallPolicy.roots`. The mutable fields rule
`CallPolicy.mixed` admits scalar and struct borrows on declared
paths, scalar copies including `var`, and struct temporaries. A
mutable argument is still a direct place from a struct or borrowed
scalar. The rule does not yet authorize a mutable borrow of a scalar
local through a local alias.

`checkedMixedCall` obtains the successful location and exclusivity
checks and uses `checkedPlaces` for the parameter types and permissions.
For an expression argument it assumes the validation result at that
position, including preservation of the variable table. Only direct
arguments need `FieldSource`. The shared traversal `evalArgsWith`
takes the preparation rule for each position. It keeps pending loads
typed in the final store and accounts for all temporary cells.
Direct and mixed calls use `PlacesApart.ofChecked` on their actual
arguments before sharing the `bindFields` proof.
`BoundCell` distinguishes a read-only struct temporary from a
temporary awaiting copy-back. Neither a read-only temporary nor a
fresh scalar copy can contribute to `parameterWrites`.

`FieldBlock.call` handles both direct and mixed arguments.
`evalCall_mixed` composes writes in the argument expressions with
the writes authorized by the actual mutable parameters. A later
argument can change a field that the outer call only reads. Cleanup
uses the type of each temporary after the body exits. The ordinary
rule in `evalTypedMixed` uses the smaller-fuel body hypothesis
throughout the expression. Explicit initializer call sites still
require their own step.

`MojoGrimoireTest/Soundness/MixedCall.lean` applies this induction
to `offset(q.a, q.a, bump(q), q.b)`, where `q` borrows a nested
pair. With `q.a` initially `1`, the pending load sees `2` after
`bump`. The pin and model agree on `4 4 3 4`, on `13 4 3 4` when
the second argument becomes `q.a + 10`, and on `5 5 3 4` for two
intervening calls. Overlapping mutable arguments are rejected.

Step 3a still needs validation of whole bodies with mutable struct
roots, including the validation premises on expression arguments,
and the statement and function inductions in `runOpFunctions` that
establish `FieldBlock` in general. The public fragment is unchanged.
