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

Step 3a still needs to carry these facts through calls with arbitrary
argument expressions, use the origins to restrict effects at return,
and integrate field assignments into the grammar and execution proofs.
The public fragment is unchanged.
