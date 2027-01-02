import VersoManual
import MojoGrimoire.Elab.Origins
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Elab.Origins`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "The origins of references: readable blocks" =>

:::moduleDocs
:::

The slots that each reference of a function body may point into.

A reference bound with `ref r = e` points into the slots of the place `e`,
or, when `e` calls a function or a method that returns a reference, into
the slots of the arguments passed to the parameters its origin names, the
receiver of a method among them; an argument that is such a call points
into the slots of its own origin arguments. It also records the places
themselves, with each reference among them replaced by its own, so that a
value built in place can be told apart from them. The destruction of values counts
every use of `r` as a use of those slots, so that the values a reference
may point into live as long as it is used: Mojo extends their lifetimes to
the reference's last use. Binding the reference is no use of a bare or
field place it only locates, though: a binding that nothing uses keeps no
value alive, while a subscript or `q^` on the way is read.

To find the signature of the method a call names, the destruction of values needs the
type of the receiver. It follows the types of the variables declared so far, which a
body that validation accepts gives.

:::readable MojoGrimoire.Elab.placeTyOf MojoGrimoire.Elab.refCallee MojoGrimoire.Elab.returnsRef MojoGrimoire.Elab.givesView
*Definition: callees.* The destruction of values follows the types of the variables
declared so far, to find the type of a place, $`p\,\hat{}` having the
type of $`p` and a value that a temporary holds the type of the call,
copy or literal that makes it, and so the signature of the method a call names. A call's signature, that of a function, of a
struct's construction or of a method, comes with its arguments, the
receiver of a method first. Its signature says whether the call returns a
reference (`returnsRef`). The value of an expression is a view when it is a
copy of one, one of two that `and` or `or` picks, or one that a place holds or a
call returns (`givesView`).
:::

:::readable MojoGrimoire.Elab.locSlots MojoGrimoire.Elab.originArgs MojoGrimoire.Elab.refSlots
*Definition: what a reference points into.* A reference to a place points
into the slots that the place touches; one returned by a call, into the
slots that the arguments passed to the parameters its origin names point
into, the receiver of a method first: a place's, or, for a call that
returns a reference in turn, its own, and for a temporary, its hidden
variable (`MojoGrimoire.Elab.tempBlock`). A value that holds pointers points
into the slots of every place that its type names, also an empty list whose type is written out. A signature with no
origin, such as a struct's construction, points into nothing. The
reference has the type of the place, or the result type of the call, in which the origin of
a pointer names what the call was given.
The slots of $`p` are used directly for a transfer $`p\,\hat{}`
passed to an origin parameter of convention `var`. When the argument
or receiver is copied into a `var` parameter, the result points into the
copy. The original can die as soon as the copy is made. A copy of a view
points where the view does, and `a and b` or `a or b` of two views where either
of them does.
:::

:::readable MojoGrimoire.Elab.expandPlace MojoGrimoire.Elab.isListPlace MojoGrimoire.Elab.wholeOrigins MojoGrimoire.Elab.refPlaces MojoGrimoire.Elab.originPlaces (pin := MojoGrimoire.Elab.pointeeOrigins) (pin := MojoGrimoire.Elab.partOrigin)
*Definition: what a reference points into, as places.* A place that a
reference is bound to, or one reached through the origin arguments of a
call or a method that returns a reference, may itself go through a
reference: each reference in it is replaced by the places that reference
may point into (`expandPlace`), so that every place names a variable that
is no reference. The places are then those of the binding's expression, or
those of the arguments passed to the parameters its origin names, the
receiver of a method among them (`refPlaces`, `originPlaces`).
For a transfer $`p\,\hat{}` to a `var` origin parameter, the expanded
places of $`p` contribute to the result reference. A copy passed to a `var`
parameter contributes no place from its source. A view passed to a `var`
parameter contributes what it shows, since a copy of a view shows the same
elements.

A part of a reference to a variable follows the same path in that
variable. After `ref r = p`, for example, `r.n` denotes `p.n`.
When a function or method returns a reference through its declared
origins, the reference may point to any part of the places they name.
Each origin is whole (`wholeOrigins`), so a part of the reference denotes
the whole place. When `wv(ref self) -> ref [self] V` returns `self.v`, the part
`self.wv().b` may lie anywhere in `self`: it keeps all of `self` alive, it
is read where all of `self` is read, and building a value in place in
`self` from it, as in `s.ws[0] = mk(s.wv().b)`, is rejected
(`argumentExclusivity`). Its steps are still the ones the program
writes, `.field b`, which order the origins of one reference among
themselves.
An operation that yields a pointer's target takes the places the
pointer may point to without making those origins whole.
:::

:::readable MojoGrimoire.Elab.rootOf MojoGrimoire.Elab.placeSteps MojoGrimoire.Elab.apartSteps MojoGrimoire.Elab.apartPlaces
*Definition: places that are apart.* A place starts from its variable, a
member of a value that a call returns from the temporary that holds it.
Two places are apart when they start
from different variables, or when a field name tells them apart at the same
depth. The steps from the variable down to a place, each index marked only
by the kind of container it subscripts, decide (`placeSteps`,
`MojoGrimoire.Check.apartSteps`). Elements are compared by their place, not
their index, since two indices may agree at run time, and a place that
holds another is no place apart from it. So `p.a` and `p.b` are apart,
while `p.a` and `p.a`, and `p.a` and `p`, are not. A value is built in place
only from places that are apart.
:::

:::readable MojoGrimoire.Elab.scopeAfter MojoGrimoire.Elab.slotsOf MojoGrimoire.Elab.indexedAfter MojoGrimoire.Elab.scopeAfter_eq_indexed MojoGrimoire.Elab.indexedSlots MojoGrimoire.Elab.slotsOf_eq_indexed (pin := MojoGrimoire.Elab.heldSlots) (pin := MojoGrimoire.Elab.refTarget) (pin := MojoGrimoire.Elab.Slots.past) (pin := MojoGrimoire.Elab.directTarget) (pin := MojoGrimoire.Elab.Slots.of) (pin := MojoGrimoire.Check.iteratorArray)
A function starts with its parameter types, the mutable parameters the
caller keeps live, and the parameters that die field by field, each with
the names of its fields. Each declaration extends the scope of the statements
that follow it in the same block. An array holding borrowed list iterators
keeps their source slots live through its last use, and a variable that holds a
pointer keeps the slots that it may point to live (`heldSlots`). Each reference records the slots that
its expression can reach through the bindings already in scope. A
reference bound to a direct target (`directTarget`), possibly through
another such reference, also records that place. After `ref r = x^`,
a use of `r.f` touches the same slots as a use of `x.f`. Sibling
branches start from the same incoming bindings and can use the same
name for references into different slots. After each statement, the scope
records which variables may lack a value on some path and which hold a
pointer to any origin (`Slots.past`). Keeping the first binding of each
name at entry and after each statement preserves the slots and types in
scope.
:::

:::readable MojoGrimoire.Elab.readsOnce MojoGrimoire.Elab.callParams MojoGrimoire.Elab.callModes MojoGrimoire.Elab.methodSigOn MojoGrimoire.Elab.methodModes MojoGrimoire.Elab.argModes MojoGrimoire.Elab.valueModes MojoGrimoire.Elab.valueParams
*Definition: operands passed by value.* A place passed to a `var`
parameter, or a value used by value (`byValueIn`), such as an
$`\mathsf{Int}`, passed to a `read` one, is passed by value: the call reads it once its arguments are
evaluated. Any other place is passed by reference, and used until the call
returns, and so is what a view shows or a pointer points to, however the view
or the pointer is passed (`readsOnce`). A comparison of pointers reads only the
pointers. The signature of what is called gives each parameter's
convention, so a `@fieldwise_init` struct takes its fields by value,
`append` its list by reference and its element by value, and `pop` its
list by reference and its index by value. `len`, which has no signature,
takes its list by reference. The standard library's `range` takes its
bounds by value regardless of how the range is used. A value used
for the last time by the header dies before the loop tests its cursor.
A method's receiver is passed by value to a
`var self`, and to a `read self` when it is used by value; the receiver's type, from the variables declared so far,
gives the method. The callee of a call of a value is passed by value, as
a function value always is, and its arguments as the parameters of its
function type say. A C function that `external_call` calls has no such type: each place passed to it is passed by
reference, a number too. So `external_call["write", Int](p.fd, …)` keeps `p` until `write` returns, and a new value such as
`p.fd + 0` does not.
A search of a list, such as `count`, compares the struct that it is given where it is, so it uses
that place until it returns, also for a struct that is used by value.
:::

:::readable MojoGrimoire.Elab.callSlots MojoGrimoire.Elab.nestedSlots
*Rule: lifetime of a returned location.* The slots behind a call used as
a place are determined in the scope of the call, including any borrowed
temporaries. Each branch starts from the same enclosing scope. A use of
the result keeps the slots it can denote alive.
:::

:::readable MojoGrimoire.Elab.boundSlots MojoGrimoire.Elab.refSlots_eq_bound
*Theorem.* A reference to a variable has the type of the first
binding of its name and the slots reached through that binding.
For example, after `ref r = x`, another reference to `r` names
the slots of `x`.
:::

```pins
MojoGrimoire.Elab.placeTyOf 9430147291210163756

MojoGrimoire.Elab.refCallee 2838935187779579922

MojoGrimoire.Elab.locSlots 9179368807699586311

MojoGrimoire.Elab.originArgs 4830623306323580066

MojoGrimoire.Elab.refSlots 10997034448375003080

MojoGrimoire.Elab.expandPlace 9957823431042351118

MojoGrimoire.Elab.isListPlace 1897012950780344559

MojoGrimoire.Elab.refPlaces 369461813297401958

MojoGrimoire.Elab.originPlaces 4679671760521273499

MojoGrimoire.Elab.rootOf 16585357466107719056

MojoGrimoire.Elab.placeSteps 15104661175571651931

MojoGrimoire.Elab.apartSteps 17347251677649809110

MojoGrimoire.Elab.apartPlaces 1710983665841829127

MojoGrimoire.Elab.scopeAfter 5715515984996004643

MojoGrimoire.Elab.slotsOf 7215169424698351794

MojoGrimoire.Elab.callModes 11746188034750515495

MojoGrimoire.Elab.readsOnce 8581066645727324733

MojoGrimoire.Elab.methodModes 3913778141552847468

MojoGrimoire.Elab.valueModes 17039085773029523499

MojoGrimoire.Elab.valueParams 8856899343527992562

MojoGrimoire.Elab.callSlots 16150895261838176709

MojoGrimoire.Elab.nestedSlots 14372734327083577345

MojoGrimoire.Elab.wholeOrigins 9657406797956770322

MojoGrimoire.Elab.callParams 13441753934951023792

MojoGrimoire.Elab.methodSigOn 4413961290988164323

MojoGrimoire.Elab.givesView 5332538554143268102

MojoGrimoire.Elab.returnsRef 10705801054979845871

MojoGrimoire.Elab.pointeeOrigins 13129636970041221122

MojoGrimoire.Elab.partOrigin 9152887431437697268

MojoGrimoire.Elab.heldSlots 4167505036860902023

MojoGrimoire.Elab.refTarget 5306944935354179029

MojoGrimoire.Elab.Slots.past 16302647016275492937

MojoGrimoire.Elab.directTarget 28848439169078167

MojoGrimoire.Elab.Slots.of 10846107171371709886

MojoGrimoire.Check.iteratorArray 17575490714977334107

MojoGrimoire.Elab.indexedAfter 6220833651003422942

MojoGrimoire.Elab.scopeAfter_eq_indexed 7630579421928078510

MojoGrimoire.Elab.indexedSlots 2721266889216054992

MojoGrimoire.Elab.slotsOf_eq_indexed 10626881440429894505

MojoGrimoire.Elab.boundSlots 10153642589126228114

MojoGrimoire.Elab.refSlots_eq_bound 7364144741059195745

MojoGrimoire.Elab.argModes 15367399024715904939
```
