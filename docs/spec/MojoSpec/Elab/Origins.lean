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

:::readable MojoGrimoire.Elab.TyEnv MojoGrimoire.Elab.placeTyOf MojoGrimoire.Elab.refCallee
*Definition: callees.* The destruction of values follows the types of the variables
declared so far, to find the type of a place, $`p\,\hat{}` having the
type of $`p` and a value that a temporary holds the type of the call,
copy or literal that makes it, and so the signature of the method a call names. A call's signature, that of a function, of a
struct's construction or of a method, comes with its arguments, the
receiver of a method first.
:::

:::readable MojoGrimoire.Elab.locSlots MojoGrimoire.Elab.originArgs MojoGrimoire.Elab.refSlots
*Definition: what a reference points into.* A reference to a place points
into the slots that the place touches; one returned by a call, into the
slots that the arguments passed to the parameters its origin names point
into, the receiver of a method first: a place's, or, for a call that
returns a reference in turn, its own, and for a temporary, its hidden
variable (`MojoGrimoire.Elab.tempBlock`). A value that holds pointers points
into the slots of every place that its type names. A signature with no
origin, such as a struct's construction, points into nothing. The
reference has the type of the place, or the result type of the call.
The slots of $`p` are used directly for a transfer $`p\,\hat{}`
passed to an origin parameter of convention `var`. When the argument
or receiver is copied into a `var` parameter, the result points into the
copy. The original can die as soon as the copy is made.
:::

:::readable MojoGrimoire.Elab.expandPlace MojoGrimoire.Elab.isListPlace MojoGrimoire.Elab.wholeOrigins MojoGrimoire.Elab.refPlaces MojoGrimoire.Elab.originPlaces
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

A part of a reference bound to a place, such as `r.n` after `ref r = p`,
has the same path in each place that the reference may point into: it is
`p.n`. A reference that a call or a method returns may point to any part of
the places that its origin names, whatever part the callee returns, so each
of them is whole (`wholeOrigins`), and a part of the reference is the whole
place. So when `wv(ref self) -> ref [self] V` returns `self.v`, the part
`self.wv().b` may lie anywhere in `self`: it keeps all of `self` alive, it
is read where all of `self` is read, and building a value in place in
`self` from it, as in `s.ws[0] = mk(s.wv().b)`, is rejected
(`argumentExclusivity`). Its steps are still the ones the program
writes, `.field b`, which order the origins of one reference among
themselves.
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

:::readable MojoGrimoire.Elab.refTarget MojoGrimoire.Elab.heldSlots MojoGrimoire.Elab.scopeAfter MojoGrimoire.Elab.slotsOf
A function starts with its parameter types, the mutable parameters the
caller keeps live, and the parameters that die field by field, each with
the names of its fields. Each declaration extends the scope of the statements
that follow it in the same block. An array holding borrowed list iterators
keeps their source slots live through its last use, and a variable that holds a
pointer keeps the slots that it may point to live (`heldSlots`). Each reference records the slots that
its expression can reach through the bindings already in scope. A
reference bound to a direct target (`directTarget`), possibly through
another such reference, also records that place. After `ref r = x^`,
a use of a part of `r` uses that part of `x` alone. Sibling
branches start from the same incoming bindings and can use the same
name for references into different slots.
:::

:::readable MojoGrimoire.Elab.readsOnce MojoGrimoire.Elab.callParams MojoGrimoire.Elab.callModes MojoGrimoire.Elab.methodSigOn MojoGrimoire.Elab.methodModes MojoGrimoire.Elab.valueModes MojoGrimoire.Elab.valueParams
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
function type say.
:::

:::readable MojoGrimoire.Elab.callSlots MojoGrimoire.Elab.nestedSlots
*Rule: lifetime of a returned location.* The slots behind a call used as
a place are determined in the scope of the call, including any borrowed
temporaries. Each branch starts from the same enclosing scope. A use of
the result keeps the slots it can denote alive.
:::

```pins
MojoGrimoire.Elab.TyEnv 8803222123172763763

MojoGrimoire.Elab.placeTyOf 17575170414069569975

MojoGrimoire.Elab.refCallee 15971580936341360951

MojoGrimoire.Elab.locSlots 17626060575311672020

MojoGrimoire.Elab.originArgs 480412664692272410

MojoGrimoire.Elab.refSlots 18424206953999993884

MojoGrimoire.Elab.expandPlace 2517313956802865533

MojoGrimoire.Elab.isListPlace 4101600429023410372

MojoGrimoire.Elab.refPlaces 10313519617200718243

MojoGrimoire.Elab.originPlaces 3046657772421244844

MojoGrimoire.Elab.rootOf 8800362755606713279

MojoGrimoire.Elab.placeSteps 775907280397521916

MojoGrimoire.Elab.apartSteps 10290526190436487275

MojoGrimoire.Elab.apartPlaces 4544523301247015277

MojoGrimoire.Elab.scopeAfter 14507407501659086708

MojoGrimoire.Elab.slotsOf 17908927532410380661

MojoGrimoire.Elab.callModes 9310310796768518886

MojoGrimoire.Elab.readsOnce 1861488279461490028

MojoGrimoire.Elab.methodModes 12188103626911138297

MojoGrimoire.Elab.refTarget 17029352274002699435

MojoGrimoire.Elab.valueModes 3195394530029342774

MojoGrimoire.Elab.valueParams 5443573040547119581

MojoGrimoire.Elab.callSlots 15506447731021345619

MojoGrimoire.Elab.nestedSlots 16028778720898819376

MojoGrimoire.Elab.wholeOrigins 16477457179297085463

MojoGrimoire.Elab.callParams 6333760135297437983

MojoGrimoire.Elab.methodSigOn 17153319336438051436

MojoGrimoire.Elab.heldSlots 0
```
