import VersoManual
import MojoGrimoire.Elab.Live
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Elab.Live`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Uses, moves and liveness: readable blocks" =>

:::moduleDocs
:::

The uses, moves and liveness that destroying values as soon as possible needs.

Mojo destroys each value as soon as possible: right after its last use.
The destruction of values finds those points with a liveness analysis that runs backwards
through each block. The unit it tracks is a slot, which the previous
section defines. A reference bound with `ref` is no slot: binding it is not
a use of a bare or field place it only locates, so an unused binding keeps
nothing alive; a subscript or `q^` on the way is read. A `mut`
parameter is live at every exit, since the caller reads it, and so is
each assigned part of one.

Validation forbids a declaration that hides a variable in scope, and a
declaration that shadows a variable of an enclosing block has a name of
its own (`unshadow`), so a name denotes one variable within its lexical
scope. The slots that die after a
simple statement follow from the slots it uses, moves and defines (`dying`).
The destruction of values drops user struct values, lists and arrays of them (`needsDrop`),
and hidden slots that must live as long as a reference into them.

:::readable MojoGrimoire.Elab.underAny MojoGrimoire.Elab.mustWrite MojoGrimoire.Elab.retained MojoGrimoire.Elab.outerOnly MojoGrimoire.Elab.outerOnly_nil MojoGrimoire.Elab.not_mem_outerOnly MojoGrimoire.Elab.mem_of_mem_outerOnly MojoGrimoire.Elab.outerOnly_filter_var MojoGrimoire.Elab.outerOnly_filter_var_mem MojoGrimoire.Elab.outerOnly_filter_singleton
*Definition: retention.* A destroyed place covers the assigned
parts it holds: a slot that such a place holds dies with it (`underAny`).
The slots a statement assigns on every later path, and the slots a block
assigns on every path to its end or to the slots a path reaches when it
leaves, are `mustWrite` and `mustWriteBlock`; a block assigns the union of
what each statement assigns on every path. An `if` assigns what both of its
branches assign, or its first one alone when its condition is `True`, a `while True` what its body assigns before it may leave, a `match` what every case assigns, a `try` what its protected body assigns, and a `finally` what
its body or its cleanup assigns: a statement that raises before the assignment
keeps what its error needs by itself. A defined part whose value is
not replaced on every later path, and whose variable is live after the
statement, stays in its variable: destroying it would leave the variable
partly built while it still holds other values (`retained`). A set of
places that die together is pruned to the places no other one holds
(`outerOnly`): destroying an outer value destroys its parts already, so
only the outer place is dropped there. The pruning changes nothing for an
empty set, for a place outside the set, and for a filtered list whose
members are all one variable.
:::

:::readable MojoGrimoire.Elab.diff
*Definition: sets of slots.* Sets of slots are lists without repeats, kept
in the order they are found. Their union $`A \cup B` is validation's;
$`A \setminus B` keeps the slots of $`A` not in $`B`.
:::

:::readable MojoGrimoire.Elab.indexUses MojoGrimoire.Elab.uses MojoGrimoire.Elab.usesList MojoGrimoire.Elab.namedList MojoGrimoire.Elab.bindUses
*Definition: uses.* An expression uses the slots of every place it reads,
copies, transfers or calls a method on, the slots its index expressions
use, and those of its arguments and of the callee of a call of a value. The
right side of `and` or `or` that a literal on the left always skips uses
nothing. A
function used as a value uses none. A use of an element of a list or an
array uses the slot of the list or array. A method call uses its receiver
only when the call evaluates it (`receiverEvaluated`):
$`p.\mathsf{\_\_init\_\_}(e)` on a bare or field place is no use of
$`p`. A temporary,
$`\mathsf{temp}~x := e`, uses the hidden variable $`x` and what $`e`
uses, and moves what $`e` moves. Arguments that an operation only looks at, as a comparison of
pointers does, use what their own expressions use (`namedList`).

A `ref` binding, $`\mathsf{ref}~x := e`, uses only what its expression
evaluates, as `bindUses` gives it. Binding a reference to a bare or field place
locates it without reading its value. An unused binding to a variable
leaves its last use unchanged. If a call supplies the location, binding
the reference still uses the operands of the call.
A place reached through an element of a list or an array is read by the
subscript that locates it, and a place reached through `p^.f` reads `p`,
so the value the place starts from, and the expressions of the indices,
are used. A call that returns a reference reads its
arguments as any call does, and a temporary origin argument is used as the
hidden variable that the binding statement fills.
:::

:::readable MojoGrimoire.Elab.Slots.received MojoGrimoire.Elab.Slots.looksWith MojoGrimoire.Elab.Slots.passed MojoGrimoire.Elab.discardUses
*Rule: giving away a pointer to any origin.* A call that is given such a pointer `p` may reach every
place that `p` may point to, so it uses them all, as does a list or a tuple made with `p`. The statements
`q = p`, `var q = p` and `_ = p` only look at it, and so do a comparison and a move of the pointer. In

```
var a = T(1)
var p: Pointer[T, MutUnsafeAnyOrigin] = Pointer(to=a)
print(p == p)
f(p)
print("end")
```

`a` lives until `f` is done. Without the call of `f`, it is destroyed at the declaration of `p`, before the comparison.
:::

:::readable MojoGrimoire.Elab.directTarget
*Definition: a direct target.* A variable or a path of fields is a
direct target, also when borrowed with a final `^`. The binding
`ref r = p^` reads the whole value when it borrows a transfer, even if
`r` is never used. Later, reading `r.f` uses only `p.f`. A subscript or
a `^` before a field keeps the path from being a direct target.
:::

:::readable MojoGrimoire.Elab.indexMoves MojoGrimoire.Elab.moves MojoGrimoire.Elab.movesList
*Definition: moves.* An expression moves away the whole slots it
transfers with `^`. Transferring a part of a slot does not move the slot:
the slot may still hold a value to destroy. With `partsOnly` set, the
same walk finds the slots from which only a part was transferred. An ASAP
drop of such a slot must check whether the last live field moved away.
Moves inside index expressions
count too. A method that takes `var self` on $`p\,\hat{}` consumes $`p`,
which the expression alone does not show: the destruction of values finds it with the
method's signature.
:::

:::readable MojoGrimoire.Elab.usesOpt MojoGrimoire.Elab.declUses
*Definition: uses of an optional expression.* None when it is absent. The
declaration of a variable with a value uses the slots of the value and those that the
pointers in its type may point to. One with no value uses nothing, though its type
names a place.
:::

:::readable MojoGrimoire.Elab.retUses
*Definition: uses of a return.* Those of its value, but `return x` of a
variable in a function that returns a reference only locates $`x`, so
$`x` dies at its last use before, or where the function starts.
:::

:::readable MojoGrimoire.Elab.locatedReads MojoGrimoire.Elab.locatedUses MojoGrimoire.Elab.defs MojoGrimoire.Elab.usesStmt MojoGrimoire.Elab.movesStmt MojoGrimoire.Elab.dying
*Definition: what dies at a simple statement.* A declaration, `ref`
binding, assignment, expression, discard or `print` uses, moves and defines slots as its parts do;
a `ref` binding uses only what its expression evaluates, not the place it
locates (`bindUses`), so a place whose only later appearance is such a
binding dies at its previous last use. A place on a line of its own uses
only what locating it reads (`locatedUses`): an element reads the value it
indexes and $`q\,\hat{}` borrows $`q`, but a bare variable or a field of one
is only located and keeps nothing alive. Such a statement, and $`p\,\hat{}` in
it, move nothing but what their index expressions transfer. An
assignment to a part of a slot, such as an element, uses the
slot that holds it, and one to an assigned part uses the variable and the
parts above it; one of a value whose type is written there uses what the type names (`written`); one through a reference uses the slots it may point
into, only those of the part it names when the reference is bound to
a place. A declaration or an assignment defines the slot and the assigned
parts below it, and never defines a part above it. The
slots that die right after it are those it uses but neither moves away nor
destroys or consumes in its expressions, and those it defines, unless they
are live after it. A value defined and never used dies right after its
definition, even when the expression that gives it destroys or consumes
the old value of the same slot, as `s = s^.consume()` does: what the
expression destroys or consumes dies before the statement defines
anything. A slot that such a destroyed or consumed value holds dies with
it: destroying an outer value destroys its parts already.
:::

:::readable MojoGrimoire.Elab.needsDrop MojoGrimoire.Elab.builtInPlace
*Definition: values that are dropped.* A number, a $`\mathsf{Bool}`, a
$`\mathsf{String}`, a function and a list end where a struct value does.
Their end prints nothing, but it ends what their memory holds: a pointer
that is still kept to the place then points to nothing. A list of pointers, or
what a loop takes from an array of them, has no end of its own, since it keeps
what they point to alive (`Slots.pointed`).
Struct values
other than ranges are dropped too, and arrays whose elements are. A
consuming list iterator drops the remaining elements. A borrowed one owns none.
A range has only scalar fields, and a program cannot see its end.

A value is built in the place it is assigned to when it is of such a type,
but a number, a $`\mathsf{Bool}` and a function are made first and
then stored (`builtInPlace`).
:::

:::readable MojoGrimoire.Elab.drops
*Definition: drops.* The `drop` statements start in the order of the
owned slots. The `var` parameters precede the local variables, each the
last declared first, with the assigned parts of each right after it in
field order. The fields of `self` in `__deinit__` start in declaration
order. Where several die at one operation, `readBlock` puts them in
the order the operation reads them. A slot the function does not own, such as a
borrowed parameter, is never dropped, and a slot below another one that
dies at the same point is destroyed with it, so only the outer slot is
dropped there. A guard selects the slots that
need `dropIfPresent`. Each such statement checks whether its slot still
holds a value.
:::

:::readable MojoGrimoire.Elab.paramSlots MojoGrimoire.Elab.paramParts
*Definition: parameter slots.* The slots of the parameters of given
conventions whose values are dropped, in declaration order: the `mut`
ones are the kept slots, and the `var` and `mut` ones are those a function
owns on entry. The assigned parts of the parameters of given conventions
are those slots of them.
:::

:::readable MojoGrimoire.Elab.declared MojoGrimoire.Elab.declaredBlock
*Definition: local variables.* The variables of a type whose values are
dropped and the hidden variables allocated for temporary origins,
in declaration order, each once; the typed discard $`\_ : t = e`
declares none. Variables of sibling blocks may share a
name, and then share a slot, since neither is live in the other.
:::

:::readable MojoGrimoire.Elab.declaredNames MojoGrimoire.Elab.declaredNamesBlock MojoGrimoire.Elab.declaredAgain
*Definition: names declared more than once.* Two blocks of a function may each
declare a variable of the same name. The order in which variables die at one
point is that of their declarations, so for such a name it differs from
one block to the other.
:::

```pins
MojoGrimoire.Elab.diff 1852676012674710668

MojoGrimoire.Elab.indexUses 16770643335645119856

MojoGrimoire.Elab.uses 14938893690362699674

MojoGrimoire.Elab.usesList 4253217086044085916

MojoGrimoire.Elab.bindUses 15629039190044063108

MojoGrimoire.Elab.directTarget 28848439169078167

MojoGrimoire.Elab.indexMoves 365342685942029623

MojoGrimoire.Elab.moves 417670670859100587

MojoGrimoire.Elab.movesList 2910471938582563000

MojoGrimoire.Elab.usesOpt 17806457867918645312

MojoGrimoire.Elab.locatedReads 12941155215473626947

MojoGrimoire.Elab.locatedUses 17197356724615662051

MojoGrimoire.Elab.defs 11121463444171387015

MojoGrimoire.Elab.usesStmt 3631790080443618170

MojoGrimoire.Elab.movesStmt 5523884724617261580

MojoGrimoire.Elab.dying 9183451138066808978

MojoGrimoire.Elab.needsDrop 8626136884173509034

MojoGrimoire.Elab.drops 10563326353566814105

MojoGrimoire.Elab.paramSlots 15486807433355018893

MojoGrimoire.Elab.declared 16308837607894065295

MojoGrimoire.Elab.declaredBlock 11722451441903566030

MojoGrimoire.Elab.underAny 7029071239266065957

MojoGrimoire.Elab.mustWrite 13736380759280889953

MojoGrimoire.Elab.retained 1458157270208567924

MojoGrimoire.Elab.outerOnly 16990068506322595485

MojoGrimoire.Elab.outerOnly_nil 2564235999914645708

MojoGrimoire.Elab.not_mem_outerOnly 10516053079755663141

MojoGrimoire.Elab.mem_of_mem_outerOnly 8519419115161145750

MojoGrimoire.Elab.outerOnly_filter_var 8121692755134364345

MojoGrimoire.Elab.outerOnly_filter_var_mem 1392088548168054463

MojoGrimoire.Elab.outerOnly_filter_singleton 16821000928041326563

MojoGrimoire.Elab.paramParts 2154422471181274828

MojoGrimoire.Elab.retUses 15542974057547038373

MojoGrimoire.Elab.builtInPlace 11489708801714530113

MojoGrimoire.Elab.declaredNames 12758284090779018090

MojoGrimoire.Elab.declaredNamesBlock 8413700122978885934

MojoGrimoire.Elab.declaredAgain 16374975779912114650

MojoGrimoire.Elab.declUses 17913450771953072707

MojoGrimoire.Elab.Slots.received 2236079014091174860

MojoGrimoire.Elab.Slots.looksWith 5742230371044183914

MojoGrimoire.Elab.Slots.passed 11627320927407532076

MojoGrimoire.Elab.namedList 6089147468791058051

MojoGrimoire.Elab.discardUses 17803289932906861829
```
