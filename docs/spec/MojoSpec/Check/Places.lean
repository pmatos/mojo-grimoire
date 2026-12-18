import VersoManual
import MojoGrimoire.Check.Places
import MojoGrimoire.Check.Stmt
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Check.Places`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Variables and places: readable blocks" =>

:::moduleDocs
:::

This section covers the variables in scope and places: how a name finds
its variable, how a place has a type and a value, how a place reached
through a reference resolves to its origins, and which references a
change invalidates.

:::readable MojoGrimoire.Check.findVar MojoGrimoire.Check.lookup MojoGrimoire.Check.setVar MojoGrimoire.Check.setVar.go MojoGrimoire.Check.bindsSourceName
*Definition: variables in scope.* A name refers to the innermost variable in
scope with that name, if there is one, and updating a variable replaces
the innermost variable with its name. This includes a loop counter
even when an outer variable has the same name. A name that nothing in scope
has is rejected (`unknownName`).
:::

:::readable MojoGrimoire.Check.iteratorOrigins MojoGrimoire.Check.iteratorArray MojoGrimoire.Check.iteratorSources MojoGrimoire.Check.iteratorArrayAccess
An array of borrowed list iterators carries the origin of its elements,
including through copies, nesting and transfers of the array. A reference
to an element needs the array itself to remain initialized. A copy of
that iterator needs only the list to remain initialized. Distinct origins
give different element types. Supplying the same list twice in an array
literal of iterators violates argument exclusivity.
:::

:::readable MojoGrimoire.Check.elemOf MojoGrimoire.Check.indexedOf MojoGrimoire.Check.fixedLength MojoGrimoire.Check.memberTy MojoGrimoire.Check.placeTy MojoGrimoire.Check.placeTy.liftM MojoGrimoire.Check.rebase MojoGrimoire.Check.resolvePlace MojoGrimoire.Check.requireInit MojoGrimoire.Check.typedPrefix MojoGrimoire.Check.requireReadable MojoGrimoire.Check.readPlace MojoGrimoire.Check.subscriptType
*Definition: reading a place.* The type of a place is the type of its
variable, then of each field or element on the way. A list's `_len`
is an `Int` place with the mutability of the list. Lists and arrays
have element places. A range subscript gives an element by value.
A String, and a variable of a literal type, has no element place at an
unspecified unit. An integer
subscript gives `ambiguousStringIndex`, even for an assignment.
A String method named without a call, such as `s.upper`, gives
`unsupportedBoundMethod`, and `s.__len__` gives `ambiguousStringLength`.
So does a method of a quoted literal that the specification defines.
The transfer $`p\,\hat{}` has the type of $`p`. An index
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
references, and the same place in every origin must be initialized, as
much of it as the origin has, since a path below a reference into a part
of an origin is taken by name and may name a field the origin lacks: a
value moved away cannot be used through a reference to it, while a part
that remains of a value whose other parts died or were moved out can be.
A bare `xs.index` cannot form a method closure. Assigning to it requires
a mutable place. The same restriction on assignment applies to $`\mathtt{\_\_init\_\_}` and
$`\mathtt{\_\_deinit\_\_}` and to the methods of a range (`memberTy`).
A place reached through a reference resolves to the same place in each of
its origins, replacing the reference variable or the call that supplies
the reference with that origin. Any other place resolves to itself.
Replacing the root of a place keeps each
$`\hat{}` on the way.
Both rejections are checks of the flow phase, which the type phase skips
(`flowCheck`): there every variable is whole and no reference is
invalidated.
:::

:::readable MojoGrimoire.Check.rangeIndexed MojoGrimoire.Check.rangeIndexBase.indexed MojoGrimoire.Check.rangeIndexBase (pin := MojoGrimoire.Check.checkAssign) (pin := MojoGrimoire.Check.subscriptType)
*Places through a range subscript.* The result of `r[i]` and any
lane of that value, such as `r[i][0]`, count as computed values
when deciding whether a place can be changed. An invalid index
earlier in the path keeps its own error. Assigning to `r[i]` gives
`immutablePlace` after typing the index. Assigning to `r[i][0]` first
checks the type of the value passed to the lane setter. This rule
also applies to augmented assignments with a computed index.
:::

:::readable MojoGrimoire.Check.shapeOf MojoGrimoire.Check.inPlace MojoGrimoire.Check.invalidates MojoGrimoire.Check.placeShapes MojoGrimoire.Check.intIndexed
*Definition: invalidation.* The shape of $`p[e]` ends in
$`[\cdot]_{\mathsf{list}}` when $`p` is a list, in
$`[\cdot]_{\mathsf{Int}}` when it is an $`\mathsf{Int}`, and in
$`[\cdot]_{\mathsf{array}}` otherwise, and $`p\,\hat{}` has
the shape of $`p`. Changing a place of
shape $`(x, \mu)` as a whole invalidates a reference into a place of
shape $`(y, \omega)` when $`x = y`, $`\mu` is a prefix of $`\omega`,
and the rest of $`\omega` holds a $`[\cdot]_{\mathsf{list}}`: the
reference points into an element of a list that the changed place holds.
Both shapes are compared with the elements of arrays left out, since an
array keeps its elements in place, and a path taken by name below a
reference may hold an array where its origin holds a list.
Changing one element does not invalidate a reference into it, and an
array keeps its elements in place. A place whose shape holds a
$`[\cdot]_{\mathsf{Int}}` goes through the element of an
$`\mathsf{Int}`, which Mojo reads with `__getitem__` and writes
with `__setitem__`: a value with no memory origin, into which no reference
may point. A place that cannot be typed is not one, and is left to the
checking that reports its error.

A place reached through a reference bound with `ref` has the shapes of
what the reference points to, each followed by the steps below the
reference, which the reference's own type gives. A reference bound to a
call that returns one points to its origins, each followed by $`\ast`
when the reference's type is not the origin's. So with
`def f(mut a: W) -> ref [a] List[Int]: return a.x`, the shape of
`ref r = f(w)[0]` is $`(w, \ast\,[\cdot]_{\mathsf{list}})`, and changing
`w` as a whole invalidates `r`. A change made through a reference changes
what it points to. A change of a whole part $`\ast` changes the whole
origin, so its last step is left out, while a change below it, such as
of an element of the list it is, changes only that place. A reference
returned within an origin may not have a $`[\cdot]_{\mathsf{list}}` in
its shape, also below $`\ast`.
:::

:::readable MojoGrimoire.Check.rejectLackedMember MojoGrimoire.Check.typeField
*Rule: a member that a struct's name lacks.* In $`S.m`, where $`S` names a
struct and no variable in scope, a member $`m` that $`S` lacks is rejected
before $`S` is looked up as a variable, so before the value assigned,
the indices and the arguments: an unknown attribute of $`S`, or
`notCopyable` for `copy`. A member that $`S` has leaves $`S` to be looked
up, which is `unknownVariable`. Typing a field $`p.f` applies this rule,
types $`p`, then the field.
:::

:::readable MojoGrimoire.Check.rejectLackedMember_run MojoGrimoire.Check.rejectLackedMember_readOnly
The rule of a member that a struct's name lacks fails only for a name that no variable in scope has, of a struct that lacks the member, and changes nothing.
:::

```pins
MojoGrimoire.Check.iteratorOrigins 17371001191730988156

MojoGrimoire.Check.iteratorArrayAccess 1551847523491057675

MojoGrimoire.Check.iteratorSources 932606760870016669

MojoGrimoire.Check.iteratorArray 2688064114169746798

MojoGrimoire.Check.findVar 5297501606184221531

MojoGrimoire.Check.lookup 9045430444349224769

MojoGrimoire.Check.setVar 13186417606285146008

MojoGrimoire.Check.setVar.go 1544094974719714913

MojoGrimoire.Check.elemOf 930883445605770887

MojoGrimoire.Check.indexedOf 8438167673047722948

MojoGrimoire.Check.fixedLength 8075184518158005818

MojoGrimoire.Check.placeTy 16020275587218843088

MojoGrimoire.Check.placeTy.liftM 16312255200435881585

MojoGrimoire.Check.rebase 9292892755861848633

MojoGrimoire.Check.resolvePlace 14355732932889609853

MojoGrimoire.Check.requireInit 16662098213804381070

MojoGrimoire.Check.readPlace 8865780632179768408

MojoGrimoire.Check.shapeOf 4823583260912162207

MojoGrimoire.Check.invalidates 4157518586562438280

MojoGrimoire.Check.intIndexed 15155628736128652149

MojoGrimoire.Check.memberTy 15791892483814379675

MojoGrimoire.Check.rejectLackedMember 18317324354543260983

MojoGrimoire.Check.typeField 16089317557444497559

MojoGrimoire.Check.rejectLackedMember_run 12619234539472519557

MojoGrimoire.Check.rejectLackedMember_readOnly 7183768292038720395

MojoGrimoire.Check.placeShapes 15821696981922980376

MojoGrimoire.Check.requireReadable 14674283729290665119

MojoGrimoire.Check.typedPrefix 2457486223890529553

MojoGrimoire.Check.inPlace 11467068653535356658

MojoGrimoire.Check.rangeIndexed 2834710257749250333

MojoGrimoire.Check.checkAssign 14783463106819417099

MojoGrimoire.Check.bindsSourceName 13531871300622531402

MojoGrimoire.Check.rangeIndexBase.indexed 3881423975916570915

MojoGrimoire.Check.subscriptType 1505037312739417016

MojoGrimoire.Check.rangeIndexBase 14057351574673965171
```
