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
A method of a String or of a quoted literal named without a call, such
as `s.upper`, gives `unsupportedBoundMethod`, or `ambiguousCall` when
the type overloads it, as a String does `strip` (`boundTextMember`), and
`s.__len__` gives `ambiguousStringLength`.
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
A method of an optional value named without a call is
`unsupportedBoundMethod`.
A view has element places too, which are places in what it shows. They may
be changed when the view can change its elements.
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

:::readable MojoGrimoire.Check.shapeOf MojoGrimoire.Check.inPlace MojoGrimoire.Check.dropFields MojoGrimoire.Check.fieldEnds MojoGrimoire.Check.stepRests MojoGrimoire.Check.stepRests.go MojoGrimoire.Check.wholeOrigin MojoGrimoire.Check.wholeOrigin.go MojoGrimoire.Check.invalidates MojoGrimoire.Check.throughPart MojoGrimoire.Check.placeShapes MojoGrimoire.Check.intIndexed
*Definition: invalidation.* The shape of $`p[e]` ends in
$`[\cdot]_{\mathsf{list}}` when $`p` is a list, in
$`[\cdot]_{\mathsf{Int}}` when it is an $`\mathsf{Int}`, and in
$`[\cdot]_{\mathsf{array}}` otherwise, and $`p\,\hat{}` has
the shape of $`p`. Changing a place of
shape $`(x, \mu)` as a whole invalidates a reference into a place of
shape $`(y, \omega)` when $`x = y`, $`\mu` names a part of $`\omega`,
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
reference, which the reference's own type gives. A reference $`r` bound to
a call that returns one points to a part of its origins that only the
callee knows: each of their shapes followed by $`\ast_r`. Its origin is the
whole origin, so against a place not reached through $`r`, $`\ast_r` and
the fields after it may be any path of fields and elements of arrays in
the origin: either place may name a part of the other, and what is left
of it holds a $`[\cdot]_{\mathsf{list}}` when the steps below $`\ast_r`
hold one. Two places reached through $`r` compare by their steps below
$`\ast_r`. Shapes carry no types, so a part of any type may be any such
path. So with `def f(mut a: W) -> ref [a] List[Int]: return a.x` and
`ref l = f(w)`, the shape of `ref e = l[0]` is
$`(w, \ast_l\,[\cdot]_{\mathsf{list}})`. A change of `w`, or of any part
of it, such as `w.b.append(4)` or `w.k = 5`, invalidates `e`, and so does
a change made through another such reference into `w`. A store into an
element, such as `l[1] = 5` or `w.b[0] = 7`, changes no list and leaves
`e` valid. Where a value is built in place, $`\ast_r` stands for the
whole origin instead: it and the fields and elements of arrays after it
are left out (`wholeOrigin`).
:::

:::readable MojoGrimoire.Check.typeSubscript MojoGrimoire.Check.lackedError? MojoGrimoire.Check.rejectLackedMember MojoGrimoire.Check.typeField
*Rule: a member that a struct's name lacks.* In $`S.m`, where $`S` names a
struct and no variable in scope, a member $`m` that $`S` lacks is rejected
before $`S` is looked up as a variable, so before the value assigned,
the indices and the arguments: an unknown attribute of $`S`, or
`notCopyable` for `copy`. A member that $`S` has leaves $`S` to be looked
up, which is `unknownVariable`. The names of the types of the prelude, of
functions and of modules follow the same rule. A subscript of a type's name
gives the type its parameters, so $`S[0]` is `arityMismatch` where $`S` takes
none, and `notAList` for a trait or a module. Any member or subscript of the
name of several functions is `ambiguousCall`. Typing a field $`p.f` applies this rule,
types $`p`, then the field.
:::

:::readable MojoGrimoire.Check.rejectLackedMember_run MojoGrimoire.Check.rejectLackedMember_readOnly
The rule of a member that a struct's name lacks fails only for a name that no variable in scope has, of a struct that lacks the member, and changes nothing.
:::

:::readable MojoGrimoire.Check.checkTupleIndex
*Rule: the range of an index into a tuple.* An index past the last element
is `constantIndexOutOfBounds` and one below zero is `negativeIndex`: there
is no counting from the end. Both are errors of instantiation, so they come
after every error of types, and only in a function that the program can
call.
:::

```pins
MojoGrimoire.Check.iteratorOrigins 11844363196610098920

MojoGrimoire.Check.iteratorArrayAccess 11495845769476770006

MojoGrimoire.Check.iteratorSources 11078957149660612303

MojoGrimoire.Check.iteratorArray 2633570467449801026

MojoGrimoire.Check.findVar 9969240668472142703

MojoGrimoire.Check.lookup 13192577418982915336

MojoGrimoire.Check.setVar 12118881794222894485

MojoGrimoire.Check.setVar.go 11515690012111610241

MojoGrimoire.Check.elemOf 10704604160504220310

MojoGrimoire.Check.indexedOf 3384130234233135905

MojoGrimoire.Check.fixedLength 3252557218340956237

MojoGrimoire.Check.placeTy 14116248648974578540

MojoGrimoire.Check.placeTy.liftM 4470197966998993238

MojoGrimoire.Check.rebase 14416319736481197764

MojoGrimoire.Check.resolvePlace 11356786076240736974

MojoGrimoire.Check.requireInit 4401835159486752308

MojoGrimoire.Check.readPlace 1457241651888432666

MojoGrimoire.Check.memberTy 4847563098848955871

MojoGrimoire.Check.rejectLackedMember 4033111727523030277

MojoGrimoire.Check.typeField 8484225438859229530

MojoGrimoire.Check.rejectLackedMember_run 6941655394339735547

MojoGrimoire.Check.rejectLackedMember_readOnly 7183768292038720395

MojoGrimoire.Check.requireReadable 10383470066270908804

MojoGrimoire.Check.typedPrefix 10143429120434420934

MojoGrimoire.Check.rangeIndexed 14575964578788004778

MojoGrimoire.Check.checkAssign 10247231352984684792

MojoGrimoire.Check.bindsSourceName 11252559561738792655

MojoGrimoire.Check.rangeIndexBase.indexed 14746953453833084920

MojoGrimoire.Check.subscriptType 15409164397495447654

MojoGrimoire.Check.rangeIndexBase 9264944186971339563

MojoGrimoire.Check.shapeOf 15969623681825101255

MojoGrimoire.Check.inPlace 6521657489279131

MojoGrimoire.Check.dropFields 16146831032459554249

MojoGrimoire.Check.fieldEnds 1773548629545888104

MojoGrimoire.Check.stepRests 11184745492281724189

MojoGrimoire.Check.stepRests.go 1298756841557743266

MojoGrimoire.Check.invalidates 13277035451238714991

MojoGrimoire.Check.throughPart 9971586746758471018

MojoGrimoire.Check.placeShapes 5416031631883292534

MojoGrimoire.Check.intIndexed 4667376468820158541

MojoGrimoire.Check.wholeOrigin 2433083551232660984

MojoGrimoire.Check.wholeOrigin.go 10008751913471653495

MojoGrimoire.Check.checkTupleIndex 9189077624081422990

MojoGrimoire.Check.typeSubscript 4776282864535645055

MojoGrimoire.Check.lackedError? 15341461185368365658
```
