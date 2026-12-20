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
type of $`p`, and so the signature of the method a call names. A call's signature, that of a function, of a
struct's construction or of a method, comes with its arguments, the
receiver of a method first.
:::

:::readable MojoGrimoire.Elab.locSlots MojoGrimoire.Elab.originArgs MojoGrimoire.Elab.refSlots
*Definition: what a reference points into.* A reference to a place points
into the slots that the place touches; one returned by a call, into the
slots that the arguments passed to the parameters its origin names point
into, the receiver of a method first: a place's, or, for a call that
returns a reference in turn, its own, and for a temporary, its hidden
variable (`MojoGrimoire.Elab.tempBlock`). A signature with no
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
parameter contributes no place from its source.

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
*Definition: places that are apart.* Two places are apart when they start
from different variables, or when a field name tells them apart at the same
depth. The steps from the variable down to a place, each index marked only
by the kind of container it subscripts, decide (`placeSteps`,
`MojoGrimoire.Check.apartSteps`). Elements are compared by their place, not
their index, since two indices may agree at run time, and a place that
holds another is no place apart from it. So `p.a` and `p.b` are apart,
while `p.a` and `p.a`, and `p.a` and `p`, are not. A value is built in place
only from places that are apart.
:::

:::readable MojoGrimoire.Elab.refTarget MojoGrimoire.Elab.scopeAfter MojoGrimoire.Elab.slotsOf
A function starts with its parameter types, the mutable parameters the
caller keeps live, and the parameters that die field by field, each with
the names of its fields. Each declaration extends the scope of the statements
that follow it in the same block. An array holding borrowed list iterators
keeps their source slots live through its last use. Each reference records the slots that
its expression can reach through the bindings already in scope. A
reference bound to a direct target (`directTarget`), possibly through
another such reference, also records that place. After `ref r = x^`,
a use of a part of `r` uses that part of `x` alone. Sibling
branches start from the same incoming bindings and can use the same
name for references into different slots.
:::

:::readable MojoGrimoire.Elab.Slots.atLoop MojoGrimoire.Elab.Slots.atLoop_quiet MojoGrimoire.Elab.heldBy MojoGrimoire.Elab.withHeld MojoGrimoire.Elab.liveStmt MojoGrimoire.Elab.liveBlock
*Definition: liveness.* A slot is live at a point when a path from there
uses it before defining it again. Liveness runs backwards:

- a declaration, with or without an initial value, or an assignment to a
  whole slot, defines the slot and the assigned parts below it, so they
  are live before only if the value uses them; an assignment to an
  assigned part uses its variable and the assigned parts above it;
- an assignment to another part of a slot uses the slot;
- an expression uses what it uses, but one on a line of its own that is a
  place uses only what locating it reads (`locatedUses`); a discard
  $`\_ = e` or a `print` uses what its expressions use;
- a `ref` binding uses what its expression evaluates, but not a bare or
  field place it only locates, so a place whose last use came earlier dies
  there even when an unused reference is bound to it; a place reached
  through an element of a list or an array is read by the subscript that
  locates it, and a place reached through `p^.f` reads `p`;
- before an `if`, the slots its test uses and those live at the start of
  either branch are live;
- before a `while`, the slots its test uses, those live after it, and those
  live at the start of its body when those two are live at its end;
- before a `return`, the slots its value uses (`retUses`) and the kept
  slots, but those its value replaces (`Slots.atReturn`);
- before a `break`, the slots live after the innermost loop, and before a
  `continue`, those live at the end of its body.

A slot destroys the assigned parts it still holds when it dies. So where a
slot dies, at a simple statement, at a `return`, at the start of a branch
or of a loop's body, or after a loop, each assigned part below it that the
statement does not define is live before (`heldBy`, `withHeld`): a path
that leaves a part's old value in its variable until the variable dies
keeps that value until then, and it dies with the variable. An
assignment to a slot whose value reads the slot's old value destroys that
value at the store, so the parts below the slot are live before it too.
To find these parts at a simple statement, first take the slots it uses,
including uses through references, and the slots it carries through from
those live after it. Of these, only the slots it uses can die there.

For the loop, one pass through the body gives the liveness of whole
slots: the body's liveness keeps each slot live after it, or removes it,
or adds it, whatever else is live. The parts that a slot dying at the loop
holds are then added to what is live after the body, and a second pass
carries them through it.
A `break` goes on with the slots live after the innermost loop, and a
`continue` with those live at the end of its body, in each pass, which a
body records only when it holds a `break` or a `continue` of its own: the
slots the test uses and those live after the loop, and in the second pass
the held parts too. That gives the same head as the loop's own, since the
body adds the same slots whatever is live at its end and at its
`continue` statements.
:::

:::readable MojoGrimoire.Elab.callParams MojoGrimoire.Elab.callModes MojoGrimoire.Elab.methodSigOn MojoGrimoire.Elab.methodModes MojoGrimoire.Elab.valueModes MojoGrimoire.Elab.valueParams
*Definition: operands passed by value.* A place passed to a `var`
parameter, or a value used by value (`byValueIn`), such as an
$`\mathsf{Int}`, passed to a `read` one, is passed by value: the call reads it once its arguments are
evaluated. Any other place is passed by reference, and used until the call
returns. The signature of what is called gives each parameter's
convention, so a `@fieldwise_init` struct takes its fields by value,
`append` its list by reference and its element by value, and `pop` its
list by reference and its index by value. `len`, which has no signature,
takes its list by reference. The standard library's `range` takes its
$`\mathsf{Int}`s by value regardless of how the range is used. A value used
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

MojoGrimoire.Elab.placeTyOf 5404941838449857316

MojoGrimoire.Elab.refCallee 15878887682361201689

MojoGrimoire.Elab.locSlots 3017544777181594299

MojoGrimoire.Elab.originArgs 7573207587848168039

MojoGrimoire.Elab.refSlots 5364540370457631229

MojoGrimoire.Elab.expandPlace 3848771669512060804

MojoGrimoire.Elab.isListPlace 4021675843023455466

MojoGrimoire.Elab.refPlaces 10778462594950731135

MojoGrimoire.Elab.originPlaces 6452934129526406718

MojoGrimoire.Elab.rootOf 11309250586572055590

MojoGrimoire.Elab.placeSteps 3704458531521103922

MojoGrimoire.Elab.apartSteps 10290526190436487275

MojoGrimoire.Elab.apartPlaces 4544523301247015277

MojoGrimoire.Elab.scopeAfter 16689159535562531573

MojoGrimoire.Elab.slotsOf 9760675283085844

MojoGrimoire.Elab.liveStmt 1696887629182761626

MojoGrimoire.Elab.liveBlock 7887461284912270342

MojoGrimoire.Elab.callModes 16138879784860261009

MojoGrimoire.Elab.methodModes 9468779272147108250

MojoGrimoire.Elab.heldBy 394740406129415764

MojoGrimoire.Elab.withHeld 14343751628532633891

MojoGrimoire.Elab.refTarget 9000749891575176396

MojoGrimoire.Elab.Slots.atLoop 6997139089126306829

MojoGrimoire.Elab.Slots.atLoop_quiet 4222719774086417118

MojoGrimoire.Elab.valueModes 4717339407805522386

MojoGrimoire.Elab.valueParams 2042827210400779427

MojoGrimoire.Elab.callSlots 7687475183559871982

MojoGrimoire.Elab.nestedSlots 16028778720898819376

MojoGrimoire.Elab.wholeOrigins 16477457179297085463

MojoGrimoire.Elab.callParams 11148504155817374742

MojoGrimoire.Elab.methodSigOn 17153319336438051436
```
