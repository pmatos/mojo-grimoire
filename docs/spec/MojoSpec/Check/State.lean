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
held whole whose inside changed, by a part of them moved out or assigned:
a field moved out of such a part must be assigned again before it ends.
The pieces are the parts built from their fields, which Mojo never counts
as initialized whole, even once every field is assigned, so they may not
be read whole. The `self` of `__init__` is the exception: once its fields
are all assigned, it is whole, unless it was moved out whole before.

A reference into an element of a list is invalidated when the list, or a
place that holds it, is changed as a whole: assigned, or passed `mut`, or
`ref` from a place that may be changed, which includes the list methods
`append` and `pop`. Changing one element of a list does not invalidate
it, and an array's elements are not invalidated by changes to the array,
since an array holds them in place. A subscript of an array that may change
invalidates it too, when the list is inside the array: Mojo
passes the array to `__getitem__` as a mutable `self`. The state
records the references bound with `ref` that are invalidated, those that
only such a subscript invalidated apart, and the
changes made so far in the current statement, so that an operand located
before a later operand changes its list is found too.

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
readOnly      \mathsf{readOnly}
refParam      \mathsf{refParam}
dying         \mathsf{dying}
alias         \mathsf{alias}(p^*, m, s, t)
```

A local variable or a `var` parameter is $`\mathsf{owned}`; the `self`
of `__init__` is $`\mathsf{constructing}`; a `mut` parameter is
$`\mathsf{mutable}`; a `read` parameter is $`\mathsf{readOnly}`; a
`ref` parameter is $`\mathsf{refParam}`, which may not be changed either,
but which Mojo subscripts as one that may; and the `self` of `__deinit__` is
$`\mathsf{dying}`. A reference bound with `ref` is
$`\mathsf{alias}(p^*, m, s, t)`: it may point into the places $`p^*`, its
origins, may be changed when $`m` holds, is subscripted as one that may
change when $`s` holds, and may point into a temporary, which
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
```

Two places that differ only in their indices have the same shape. The
element of an $`\mathsf{Int}` is a step of its own, since it is no
location.
:::

:::readable MojoGrimoire.Check.Path MojoGrimoire.Check.VarState MojoGrimoire.Check.Phase MojoGrimoire.Check.State MojoGrimoire.Check.CheckM MojoGrimoire.Check.Stage MojoGrimoire.Check.flowCheckAt MojoGrimoire.Check.flowCheck MojoGrimoire.Check.flowThrowAt MojoGrimoire.Check.flowThrow MojoGrimoire.Check.InstEvent MojoGrimoire.Check.restoreKeeping MojoGrimoire.Check.inTypePhase MojoGrimoire.Check.instCheck MojoGrimoire.Check.instThrow MojoGrimoire.Check.instRecord
Reachable paths must meet ownership rules. After a return, or after both branches return, later statements still require valid names and types.
*Definition: validation's state.* A path $`\pi = f_1 \dots f_n` names a
part of a variable: the empty path $`\epsilon` is the variable itself, and
$`f_1 \dots f_n` its field $`f_1.\dots.f_n`. For each variable in scope,
innermost first, the state holds its name, type and access, the set
$`U` of its uninitialized parts, the set $`M` of its parts moved out
with `^` and not assigned again, $`\epsilon` for the variable moved out
whole, and three sets for a struct built field by field: the set
$`H` of its parts that may hold a value, on some path through the
function; the set $`T` of its touched parts, held whole when a part
inside them was moved out or assigned; and the set $`P` of its pieces,
the parts built from their fields, which Mojo never counts as whole. The state also says whether the current
point can be reached; after a `return` it cannot. It holds the set of
references bound with `ref` that are invalidated, the set of those that
only a subscript of an array invalidated, and the shapes of the
places changed as a whole so far in the current statement, in order. The state holds the phase too, type, flow or instantiation
(`Phase`): each phase skips the checks of the others (`flowCheck` and
`instCheck`, and `flowThrow` and `instThrow` for one that rejects),
but where a flag turns every check on (`allChecks`). The instantiation
phase records, the latest first, the calls of a body and the errors that
fail as a call does (`InstEvent`, `instRecord`), which a state restored
to an earlier one keeps (`restoreKeeping`). What Mojo types
before it reads is checked in the type phase, whatever the phase
(`inTypePhase`), even under a check with every check on. Another flag leaves out the checks of
implicit copies while a call's arguments are matched again before their
copies (`copyChecks`), and another rejects every temporary origin
argument (`strictOrigins`); an accepted temporary is named and kept
alive, a place's index among them. A last flag
rejects the test of an $`\mathsf{Int}` or a list, in the check of a
program that holds a constant test that makes code dead (`folds`). It
holds, last, the structs that the program's declarations resolve in their
order (`resolved`, `resolvedInOrder`), the same for every body of the
program. The flow phase checks a function up to a
stage (`Stage`), in the order in which Mojo reports them: the
uses and what the function leaves at a return, then the values that may
not end. A check of uses runs in both stages, one of ends only in the
last (`flowCheckAt`). Validation
runs in a monad that reads and updates this state and may reject the
program.
:::

:::readable MojoGrimoire.Check.splitPlace MojoGrimoire.Check.splitPlace.indexed MojoGrimoire.Check.throughTransfer MojoGrimoire.Check.elementThroughTransfer
*Definition: the parts of a place.* A place is a variable and a path:
$`x` is $`x` with $`\epsilon`, and $`p.f` is the variable of $`p`
with the path of $`p` followed by $`f`. Validation does not follow the
elements of a list or an array: the path of a place that goes through
$`p[e]` stops at $`p`, so an element counts as initialized when its list
or array is. $`p\,\hat{}` has the variable and path of $`p`. A place is
reached through a transfer when $`p\,\hat{}` is on its way down from its
variable, not counting its indices: nothing may be changed through it.
It goes through an element of a place reached through a transfer when
an index follows $`p\,\hat{}` on that way down, as in $`p\,\hat{}.l[0]`.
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

:::readable MojoGrimoire.Check.findVar MojoGrimoire.Check.lookup MojoGrimoire.Check.setVar MojoGrimoire.Check.setVar.go
*Definition: variables in scope.* A name refers to the innermost variable in
scope with that name, if there is one, and updating a variable replaces
the innermost variable with its name. An unknown name is rejected.
:::

:::readable MojoGrimoire.Check.elemOf MojoGrimoire.Check.indexedOf MojoGrimoire.Check.fixedLength MojoGrimoire.Check.placeTy MojoGrimoire.Check.placeTy.liftM MojoGrimoire.Check.rebase MojoGrimoire.Check.resolvePlace MojoGrimoire.Check.requireInit MojoGrimoire.Check.readPlace
*Definition: reading a place.* The type of a place is the type of its
variable, then of each field or element on the way; only a list or an
array has elements, and $`p\,\hat{}` has the type of $`p`. An index
may also go into an $`\mathsf{Int}`, a SIMD vector of width 1, whose one
element, at index 0, is the $`\mathsf{Int}` itself. An array of
$`n` elements, and an $`\mathsf{Int}`, fix how many elements they have:
$`n` and 1. Reading a place's value needs the
part it names to be initialized, with no part in $`M` or $`P` at or
below it, and is otherwise rejected as a use of an uninitialized value: a
field moved out and refilled one sub-field at a time is still not whole,
and nor is a struct built field by field, even once every field is
assigned, as Mojo reports. Through a
reference, the reference must be in neither set of invalidated
references, and the same place in every origin must be initialized: a
value moved away cannot be used through a reference to it, while a part
that remains of a value whose other parts died or were moved out can be.
A place reached through a reference resolves to the same place in each of
its origins, the reference's variable replaced by the origin; any other
place resolves to itself. Replacing the variable of a place keeps each
$`\hat{}` on the way.
Both rejections are checks of the flow phase, which the type phase skips
(`flowCheck`): there every variable is whole and no reference is
invalidated.
:::

:::readable MojoGrimoire.Check.shapeOf MojoGrimoire.Check.invalidates MojoGrimoire.Check.intIndexed
*Definition: invalidation.* The shape of $`p[e]` ends in
$`[\cdot]_{\mathsf{list}}` when $`p` is a list, in
$`[\cdot]_{\mathsf{Int}}` when it is an $`\mathsf{Int}`, and in
$`[\cdot]_{\mathsf{array}}` otherwise, and $`p\,\hat{}` has
the shape of $`p`. Changing a place of
shape $`(x, \mu)` as a whole invalidates a reference into a place of
shape $`(y, \omega)` when $`x = y`, $`\mu` is a prefix of $`\omega`,
and the rest of $`\omega` holds a $`[\cdot]_{\mathsf{list}}`: the
reference points into an element of a list that the changed place holds.
Changing one element does not invalidate a reference into it, and an
array keeps its elements in place. A place whose shape holds a
$`[\cdot]_{\mathsf{Int}}` goes through the element of an
$`\mathsf{Int}`, which Mojo reads with `__getitem__` and writes
with `__setitem__`: a value with no memory origin, into which no reference
may point. A place that cannot be typed is not one, and is left to the
checking that reports its error.
:::

```pins
MojoGrimoire.Check.Access 10407628009956681730

MojoGrimoire.Check.ShapeStep 7797084171291949014

MojoGrimoire.Check.Shape 14404499502092690302

MojoGrimoire.Check.Path 16333908921507718297

MojoGrimoire.Check.VarState 5423415296378895444

MojoGrimoire.Check.Phase 14542947424897948214

MojoGrimoire.Check.State 10085953411710422067

MojoGrimoire.Check.CheckM 15563031731104366237

MojoGrimoire.Check.Stage 14398618284612693422

MojoGrimoire.Check.flowCheckAt 3118150843296716810

MojoGrimoire.Check.flowCheck 15136567109118450780

MojoGrimoire.Check.flowThrowAt 12109994946986274208

MojoGrimoire.Check.flowThrow 8185863004467649543

MojoGrimoire.Check.InstEvent 6456791325905002468

MojoGrimoire.Check.restoreKeeping 12600058592436570854

MojoGrimoire.Check.inTypePhase 10968234306873219001

MojoGrimoire.Check.instCheck 4199956552677207540

MojoGrimoire.Check.instThrow 6350863323766318582

MojoGrimoire.Check.instRecord 13968386117589992927

MojoGrimoire.Check.splitPlace 8045017396450353270

MojoGrimoire.Check.splitPlace.indexed 17280872500650298063

MojoGrimoire.Check.throughTransfer 11069123212486386922

MojoGrimoire.Check.elementThroughTransfer 17207818904372136081

MojoGrimoire.Check.initialized 16070083054110685247

MojoGrimoire.Check.uninitialize 10397713103051784277

MojoGrimoire.Check.partTy 5709932917536265718

MojoGrimoire.Check.remainder 5258765057820843254

MojoGrimoire.Check.initPart 10174916111321627397

MojoGrimoire.Check.partPlace 16308345245353529059

MojoGrimoire.Check.below 2204694008738411874

MojoGrimoire.Check.union 8359605483939229510

MojoGrimoire.Check.atOrBelow 295891643722991109

MojoGrimoire.Check.partsWithin 11196244702549720320

MojoGrimoire.Check.above 1687328629887440970

MojoGrimoire.Check.piecesTo 12720132650290453631

MojoGrimoire.Check.findVar 5297501606184221531

MojoGrimoire.Check.lookup 10260878475915114464

MojoGrimoire.Check.setVar 12719411793019421260

MojoGrimoire.Check.setVar.go 1544094974719714913

MojoGrimoire.Check.elemOf 2038829254613520092

MojoGrimoire.Check.indexedOf 5768248230092297058

MojoGrimoire.Check.fixedLength 6848087986910517988

MojoGrimoire.Check.placeTy 6525265696272757347

MojoGrimoire.Check.placeTy.liftM 16312255200435881585

MojoGrimoire.Check.rebase 7859954303990617609

MojoGrimoire.Check.resolvePlace 2992867137871428148

MojoGrimoire.Check.requireInit 16662098213804381070

MojoGrimoire.Check.readPlace 11205953941526767594

MojoGrimoire.Check.shapeOf 13226368123174824816

MojoGrimoire.Check.invalidates 6150879350001797368

MojoGrimoire.Check.intIndexed 15155628736128652149
```
