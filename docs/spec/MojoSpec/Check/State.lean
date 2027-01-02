import VersoManual
import MojoGrimoire.Check.State
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Check.State`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "The checker's state: readable blocks" =>

:::moduleDocs
:::

What validation knows at each point of a function body: the variables in
scope, how the function holds each one, and which parts of each are
initialized.

A part of a variable is a path of field names from the variable: the empty
path is the whole variable, and `[f, g]` is its field `f.g`. The state of a
variable is the list of its uninitialized parts. An initialized variable has
none, and one that is declared without a value, or whose value was
transferred, has the whole variable, the empty path. Moving a field out adds
that field's path. A part is initialized when no uninitialized part is
above or below it. The elements of a list or an array are not parts: they
are initialized whenever the list or array is, and so is the element of an
`Int`, the `Int` itself.

A variable also records the fields moved out of it with `^` that it has not
been given again. Mojo cannot destroy a struct with such a field
missing, nor overwrite it, so while the variable still holds a part, or
when the field was moved out of a part held whole, the variable may not
end, and no part above such a field may be assigned, until that same field
is assigned again.
Assigning its sub-fields one by one does not count: until then, the field
and the parts above it may not be read whole. A variable moved out whole is
recorded as moved too, at the empty path.

Mojo builds a struct field by field when its fields are assigned while it
is uninitialized, and treats it otherwise than one initialized whole.
The state records three more lists of parts for it. The parts that may
hold a value, on some path through the function, are what destroying the
variable destroys: a variable that holds nothing may end even with fields
moved out, since nothing of it is destroyed. The touched parts are those
held whole whose inside changed, by a part of them moved out or assigned,
and fields moved out of such owners. This remembers which moves require
replacement even when a different branch moves the owner whole.
The pieces are the parts built from their fields, which Mojo never counts
as initialized whole, even once every field is assigned, so they may not
be read whole. The `self` of `__init__` is the exception: once its fields
are all assigned, it is whole, unless it was moved out whole before.

A reference into an element of a list is invalidated when the list, or a
place that holds it, is changed as a whole: assigned, or passed `mut`,
which includes the list methods `append` and `pop`. Changing one element
of a list does not invalidate it, and an array's elements are not
invalidated by changes to the array, since an array holds them in place.
Passing a place `ref` or `read`, or subscripting it, changes nothing. The
state records the references bound with `ref` that are invalidated, and
the changes made so far in the current statement, so that an operand
located before a later operand changes its list is found too.

Validation checks a program in three phases, which report Mojo's
tiers of errors (`Phase`): the type phase skips the checks of the later
phases, uses of what is uninitialized and of invalidated references among
them, so that in it every variable is whole.

:::readable MojoGrimoire.Check.Access
*Definition: access.* How a function holds a variable:

```grammar MojoGrimoire.Check.Access
a
owned         \mathsf{owned}
constructing  \mathsf{constructing}
mutable       \mathsf{mutable}
iteration     \mathsf{iteration}
iteratorArray \mathsf{iteratorArray}(p^*)
readOnly      \mathsf{readOnly}
refParam      \mathsf{refParam}
dying         \mathsf{dying}
alias         \mathsf{alias}(p^*, s^*, m, t)
```

A local variable or a `var` parameter is $`\mathsf{owned}`; the `self`
of `__init__` is $`\mathsf{constructing}`; a `mut` parameter is
$`\mathsf{mutable}`; a `read` parameter is $`\mathsf{readOnly}`; a
`ref` parameter is $`\mathsf{refParam}`, which may not be changed either;
and the `self` of `__deinit__` is
$`\mathsf{dying}`. An array of borrowed list iterators owns its
elements but depends on the list origins they share. A range counter
or an element taken in a consuming list loop has
$`\mathsf{iteration}` access. It cannot be assigned to or passed
`mut`, but a reference bound directly to it can change that iteration's
value. A borrowed list loop instead binds an immutable reference.
A reference bound with `ref` is
$`\mathsf{alias}(p^*, s^*, m, t)`: it may point into the places $`p^*`, its
origins, whose shapes, down to what it points to, are $`s^*`, may be
changed when $`m` holds, and may point into a temporary, which
$`p^*` leaves out, when $`t` holds.
:::

:::readable MojoGrimoire.Check.ShapeStep MojoGrimoire.Check.Shape
*Definition: shapes.* The shape of a place is its variable and the steps
down from it, with indices left out:

```grammar MojoGrimoire.Check.ShapeStep
\sigma
field      .f
listElem   [\cdot]_{\mathsf{list}}
arrayElem  [\cdot]_{\mathsf{array}}
intElem    [\cdot]_{\mathsf{Int}}
part       \ast_r
```

Two places that differ only in their indices have the same shape. The
element of an $`\mathsf{Int}` is a step of its own, since it is no
location. The step $`\ast_r` is the part of an origin that the reference
$`r`, which a call returned, points to: a path of fields and elements of
arrays that the callee chose and its signature does not name. An element
of a list has an origin of its own, so no such path holds one.
:::

:::readable MojoGrimoire.Check.ChangeLog MojoGrimoire.Check.ChangeLog.empty MojoGrimoire.Check.ChangeLog.push MojoGrimoire.Check.ChangeLog.drop MojoGrimoire.Check.ChangeLog.drop_eq MojoGrimoire.Check.ChangeLog.drop_length
The history of changes starts empty. A change adds the shape of the
affected place, and the number of changes so far marks a point in the
history. The changes since a mark are exactly the suffix after that many
changes in chronological order. There are none since the current mark.
:::

:::readable MojoGrimoire.Check.Path MojoGrimoire.Check.VarState MojoGrimoire.Check.State MojoGrimoire.Check.CheckM MojoGrimoire.Check.flowCheckAt MojoGrimoire.Check.flowCheck MojoGrimoire.Check.flowThrowAt MojoGrimoire.Check.flowThrow MojoGrimoire.Check.LoopEdge MojoGrimoire.Check.Clause MojoGrimoire.Check.restoreKeeping MojoGrimoire.Check.inTypePhase MojoGrimoire.Check.instCheck MojoGrimoire.Check.instThrow MojoGrimoire.Check.instRecord MojoGrimoire.Check.withFlag MojoGrimoire.Check.withStanding MojoGrimoire.Check.standingLiteral MojoGrimoire.Check.intSingle? MojoGrimoire.Check.builtInTurn MojoGrimoire.Check.withSlotted
Reachable paths must meet ownership rules. A literal condition may rule out a path, and a return ends one. Unreachable statements still require valid names and types.
*Definition: validation's state.* A path $`\pi = f_1 \dots f_n` names a
part of a variable: the empty path $`\epsilon` is the variable itself, and
$`f_1 \dots f_n` its field $`f_1.\dots.f_n`. For each variable in scope,
innermost first, the state holds its name, type and access, the set
$`U` of its uninitialized parts, the set $`M` of its parts moved out
with `^` and not assigned again, $`\epsilon` for the variable moved out
whole, and three sets for a struct built field by field: the set
$`H` of its parts that may hold a value, on some path through the
function, the set $`T` of touched owners and fields moved from them,
and the set $`P` of its pieces,
the parts built from their fields, which Mojo never counts as whole. The state also says whether the current
point can be reached; after a `return`, a `break` or a `continue` it
cannot. Inside a loop's body, it holds how many variables are in scope
outside the body, and what the body's `break` statements and its
`continue` statements leave so far, joined (`LoopEdge`), which a state
restored to an earlier one keeps. It holds the same for the case of a `match`
around the point and its failures, and for the errors
and the `return` statements that leave the body of each `try` and `finally`
around the point (`Clause`), marks an operation whose error edge has not
left yet, and says for which way out a cleanup is checked. In a handler that no
error reaches, it holds the parameters that count as having a value there. It holds the set of
references bound with `ref` that are invalidated, and the shapes of the
places changed as a whole so far in the current statement, in order. The state holds the phase too, type, flow or instantiation
(`Phase`): each phase skips the checks of the others (`flowCheck` and
`instCheck`, and `flowThrow` and `instThrow` for one that rejects). The instantiation
phase records, the latest first, the calls of a body and the errors that
fail as a call does (`InstEvent`, `instRecord`), which a state restored
to an earlier one keeps (`restoreKeeping`). What Mojo types
before it reads is checked in the type phase, whatever the phase
(`inTypePhase`). A flag leaves out the checks of
implicit copies while a call's arguments are matched again before their
copies (`copyChecks`), and another rejects every temporary origin
argument (`strictOrigins`); an accepted temporary is named and kept
alive, a place's index among them. A last flag
rejects the test of an $`\mathsf{Int}` or a list, in the check of a
program that holds a constant test that makes code dead (`folds`).
Another says whether the literal being checked is a value where it
stands, so that it builds each literal among its elements in its turn
(`standing`); a check runs with it set or cleared, and restores it after
(`withStanding`, as `withFlag` does for any such flag). A literal stands
so when a list or an array type is expected of it (`standingLiteral`),
and `builtInTurn` says which of its elements are such literals, a literal
`[a]` of one $`\mathsf{Int}` being read as `a` is (`intSingle?`).
Two more say that what is checked was typed `ahead`, and that the literals in it were `matched`
with their types then.
Another says whether the operand being checked is one of an operation
that calls its late getters once all its operands are evaluated
(`slotted`, `withSlotted`); the changes of such getters wait for their
operations in the state, innermost last (`deferred`), those of the
operation being checked from a mark (`slotFrom`). It
holds, last, what the callees of the program resolve to (`resolved`,
`resolvedInOrder`), the same for every body of the program. The flow phase checks a function up to a
stage (`Stage`), in the order in which Mojo reports them: the
uses and what the function leaves at a return, then the values that may
not end, then those that only a call may destroy. A check of uses runs in every
stage, and one of ends or of deaths only in its own (`flowCheckAt`). Validation
runs in a monad that reads and updates this state and may reject the
program.
:::

:::readable MojoGrimoire.Check.splitPlace MojoGrimoire.Check.splitPlace.indexed MojoGrimoire.Check.assignsSelf MojoGrimoire.Check.throughTransfer MojoGrimoire.Check.elementThroughTransfer
*Definition: the parts of a place.* A place has a root and a path.
The root is a variable or the identity of a call returning a location.
$`x` is $`x` with $`\epsilon`, and $`p.f` is the variable of $`p`
with the path of $`p` followed by $`f`. Validation does not follow the
elements of a list or an array: the path of a place that goes through
$`p[e]` stops at $`p`, so an element counts as initialized when its list
or array is. An element of a tuple is initialized, and dies, with the whole
tuple in the same way, although it is a place apart from the others. The
exception is a tuple taken apart by a pattern, whose elements move out one by
one as the fields of a struct do. $`p\,\hat{}` has the variable and path of $`p`. An
assignment gives a variable or a field its own value when both sides are the
same place, with or without a transfer (`assignsSelf`). A place is
reached through a transfer when $`p\,\hat{}` is on its way down from its
variable, not counting its indices: nothing may be changed through it.
It goes through an element of a place reached through a transfer when
an index follows $`p\,\hat{}` on that way down, as in $`p\,\hat{}.l[0]`.
:::

:::readable MojoGrimoire.Check.mutableBinding
*Direct references.* A reference bound directly to a variable can
change it when the variable itself may change or is a loop counter.
Changing a field or element through a reference requires a mutable
variable. A reference cannot change an element reached through a transfer.
:::

:::readable MojoGrimoire.Check.initialized MojoGrimoire.Check.uninitialize
*Definition: initialized parts.* With $`\pi \preceq \rho` for "$`\pi` is
a prefix of $`\rho`", the part $`\rho` is initialized in $`U` when no
uninitialized part is above or below it:

17163`\mathrm{init}(U, \rho) \iff \forall \pi \in U.\ \pi \not\preceq \rho \wedge \rho \not\preceq \pi`

Uninitializing $`\rho` leaves $`U` alone if a part above $`\rho` is
already uninitialized, and otherwise adds $`\rho` and removes the parts
below it.
:::

:::readable MojoGrimoire.Check.partTy MojoGrimoire.Check.remainder MojoGrimoire.Check.initPart
*Definition: initializing a part.* Initializing $`\rho` removes from
$`U` the parts below $`\rho`. If a part $`\pi` above $`\rho` is
uninitialized, as when `__init__` sets the first field of `self`,
$`\pi` is split: it is replaced by the parts of $`\pi` that are not on
the way down to $`\rho`, the other fields of each struct passed on the
way, which stay uninitialized. `partTy` gives the type of a part, and
`remainder` the parts left on the way down.
:::

:::readable MojoGrimoire.Check.partPlace MojoGrimoire.Check.below MojoGrimoire.Check.union
*Definition: parts and sets of parts.* The part $`\pi` of the variable
$`x` is the place $`x.\pi`. The parts of $`U` strictly below $`\rho`
are the $`\sigma` with $`\rho\sigma \in U` and $`\sigma \neq \epsilon`.
Sets are lists without repeats, kept in the order they are found:
$`A \cup B` keeps $`A` and adds the elements of $`B` not in it.
:::

:::readable MojoGrimoire.Check.atOrBelow MojoGrimoire.Check.partsWithin MojoGrimoire.Check.above MojoGrimoire.Check.piecesTo
*Definition: parts around a part.* The parts of $`U` at or below $`\rho`
are the $`\sigma` with $`\rho\sigma \in U`, $`\epsilon` included. The
parts of $`\rho` within a set of parts such as $`H` or $`U` are all of
$`\rho`, $`\{\epsilon\}`, when a part of the set is $`\rho` or above
it, and otherwise the parts of the set strictly below $`\rho`. The parts of $`H`
strictly above $`\rho` are the $`\pi \in H` with $`\pi \preceq \rho`
and $`\pi \neq \rho`. When $`\pi`, strictly above $`\rho`, is
uninitialized, assigning $`\rho` builds from their fields the parts from
$`\pi` down to the part just above $`\rho`.
:::

:::readable MojoGrimoire.Check.checkRaises
*Permission to raise.* A function declared with `raises` may propagate an
error to its caller. A `try` suite with an `except` clause may also
raise. The permission ends at the end of that suite. A raising call
elsewhere fails with `raisingCall`, even if this particular call would
succeed. Check the effect of the selected overload after its arguments
match and before converting the result. A call that can raise marks the
error edge that it leaves by once its moves are done, and the type of its error.
:::

```pins
MojoGrimoire.Check.checkRaises 13548150950006310715

MojoGrimoire.Check.Access 8977502636847598518

MojoGrimoire.Check.ShapeStep 6255269356869566053

MojoGrimoire.Check.Shape 17179784666130216296

MojoGrimoire.Check.ChangeLog 8388287600249377687

MojoGrimoire.Check.ChangeLog.empty 6316135326788921992

MojoGrimoire.Check.ChangeLog.push 16716128635951099201

MojoGrimoire.Check.ChangeLog.drop 600888188707504645

MojoGrimoire.Check.ChangeLog.drop_eq 5839251154125268773

MojoGrimoire.Check.ChangeLog.drop_length 1393715548921138716

MojoGrimoire.Check.Path 3423132348887796262

MojoGrimoire.Check.VarState 5423415296378895444

MojoGrimoire.Check.State 7971911923057819208

MojoGrimoire.Check.CheckM 11609401921472024557

MojoGrimoire.Check.flowCheckAt 16347447286268939476

MojoGrimoire.Check.flowCheck 11478523732496153148

MojoGrimoire.Check.flowThrowAt 6603202760901971421

MojoGrimoire.Check.flowThrow 1450376575760172311

MojoGrimoire.Check.restoreKeeping 11210627663736466176

MojoGrimoire.Check.inTypePhase 14925547271986500074

MojoGrimoire.Check.instCheck 17745697652900216963

MojoGrimoire.Check.instThrow 18056998334964778563

MojoGrimoire.Check.instRecord 5235289951772647422

MojoGrimoire.Check.splitPlace 15208007830925109109

MojoGrimoire.Check.splitPlace.indexed 17080361453271531035

MojoGrimoire.Check.throughTransfer 8219656268208220306

MojoGrimoire.Check.assignsSelf 10094036756262139425

MojoGrimoire.Check.elementThroughTransfer 12491546711232732471

MojoGrimoire.Check.initialized 5210359915312941177

MojoGrimoire.Check.uninitialize 13267010780314078733

MojoGrimoire.Check.partTy 4896087051965964347

MojoGrimoire.Check.remainder 5646942180145589581

MojoGrimoire.Check.initPart 11614743367907665464

MojoGrimoire.Check.partPlace 9456358679860567619

MojoGrimoire.Check.below 16449062520634926760

MojoGrimoire.Check.union 7682555542793989691

MojoGrimoire.Check.atOrBelow 8426672125716056901

MojoGrimoire.Check.partsWithin 5736132813056865246

MojoGrimoire.Check.above 8774793291282123170

MojoGrimoire.Check.piecesTo 14559037655287088923

MojoGrimoire.Check.LoopEdge 12965277890603818589

MojoGrimoire.Check.mutableBinding 4654794443868805043

MojoGrimoire.Check.withStanding 7557257869134970202

MojoGrimoire.Check.standingLiteral 1954684127600299060

MojoGrimoire.Check.builtInTurn 2284118150531543237

MojoGrimoire.Check.withSlotted 13220179958082436731

MojoGrimoire.Check.withFlag 12006789565860118476

MojoGrimoire.Check.intSingle? 8851036987837617635

MojoGrimoire.Check.Clause 9186661936764279388
```
