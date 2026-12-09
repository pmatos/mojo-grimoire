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
through each block. The unit it tracks is a slot: a variable, except in a
`__deinit__`, where each field of `self` is a slot of its own, since Mojo
destroys the fields of a value being destroyed one by one, each after its
own last use. A reference bound with `ref` is no slot: a use of it is a use
of every slot it may point into, while binding it is not a use of a bare or
field place it only locates, so an unused binding keeps nothing alive; a
subscript or `q^` on the way is read. A `mut`
parameter is live at every exit, since the caller reads it.

Validation forbids a declaration that hides a variable in scope, so a name
denotes one variable within its lexical scope. The slots that die after a
simple statement follow from the slots it uses, moves and defines (`dying`).
The destruction of values drops struct values, lists and arrays of them (`needsDrop`),
and hidden slots that must live as long as a reference into them.

:::readable MojoGrimoire.Elab.Slots MojoGrimoire.Elab.Slots.of MojoGrimoire.Elab.Slots.isSlot
*Definition: slots.* A slot is what the destruction of values destroys on its own. It is
a variable, except in `__deinit__`, where each field $`f` of `self` is
the slot $`\mathit{self}.f`. A use of a place touches the slot of its
variable, through any $`p\,\hat{}` on the way; in `__deinit__`, a use of $`\mathit{self}.f.\ldots` touches
$`\mathit{self}.f`, and a use of `self` itself touches every field. A
place is a whole slot when transferring it or assigning to it moves or
defines the slot: a variable, other than `self` in `__deinit__`, or a
field of `self` there. A
reference is no slot: a use of it touches every slot it may point into, so
that their values live as long as it is used. A reference also records the
places it may point into, with each reference among them replaced by its
own, so that a value built in place can be told apart from them. The `mut`
parameters whose
values are dropped, `self` among them, are kept: the caller reads them once
the function returns.
:::

:::readable MojoGrimoire.Elab.diff
*Definition: sets of slots.* Sets of slots are lists without repeats, kept
in the order they are found. Their union $`A \cup B` is validation's;
$`A \setminus B` keeps the slots of $`A` not in $`B`.
:::

:::readable MojoGrimoire.Elab.indexUses MojoGrimoire.Elab.uses MojoGrimoire.Elab.usesList MojoGrimoire.Elab.bindUses
*Definition: uses.* An expression uses the slots of every place it reads,
copies, transfers or calls a method on, the slots its index expressions
use, and those of its arguments. A use of an element of a list or an
array uses the slot of the list or array. A temporary,
$`\mathsf{temp}~x := e`, uses the hidden variable $`x` and what $`e`
uses, and moves what $`e` moves.

A `ref` binding, $`\mathsf{ref}~x := e`, uses only what its expression
evaluates, as `bindUses` gives it. Binding a reference to a bare or field place
locates it without reading its value, so an unused binding is no use of
it: the place dies at its previous last use.
A place reached through an element of a list or an array is read by the
subscript that locates it, and a place reached through `p^.f` reads `p`,
so the value the place starts from, and the expressions of the indices,
are used. A call that returns a reference reads its
arguments as any call does, and a temporary origin argument is used as the
hidden variable that the binding statement fills.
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

:::readable MojoGrimoire.Elab.usesOpt
*Definition: uses of an optional expression.* None when it is absent.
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
assignment to a part of a slot, such as an element or a field, uses the
slot that holds it, and one through a reference the slots it may point
into. The
slots that die right after it are those it uses but neither moves away nor
destroys or consumes in its expressions, and those it defines, unless they
are live after it. A value defined and never used dies right after its
definition, even when the expression that gives it destroys or consumes
the old value of the same slot, as `s = s^.consume()` does: what the
expression destroys or consumes dies before the statement defines
anything.
:::

:::readable MojoGrimoire.Elab.needsDrop
*Definition: values that are dropped.* Only values of struct type, and
lists and arrays of values that are dropped. Values of $`\mathsf{Int}`,
$`\mathsf{Bool}`, string and $`\mathsf{None}` type have no destruction a
program can observe.
:::

:::readable MojoGrimoire.Elab.drops
*Definition: drops.* The `drop` statements for a set of slots, in the
order of the slots the function owns, which is the order in which Mojo destroys values that die at once: its `var` parameters, then its
local variables, each the last declared first; in `__deinit__`, the fields
of `self` in their order. A slot the function does not own, such as a
borrowed parameter, is never dropped. A guard selects the slots that
need `dropIfPresent`. Each such statement checks whether its slot still
holds a value.
:::

:::readable MojoGrimoire.Elab.paramSlots
*Definition: parameter slots.* The slots of the parameters of given
conventions whose values are dropped, in declaration order: the `mut`
ones are the kept slots, and the `var` and `mut` ones are those a function
owns on entry.
:::

:::readable MojoGrimoire.Elab.declared MojoGrimoire.Elab.declaredBlock
*Definition: local variables.* The variables of a type whose values are
dropped and the hidden variables allocated for temporary origins,
in declaration order, each once. Variables of sibling blocks may share a
name, and then share a slot, since neither is live in the other.
:::

```pins
MojoGrimoire.Elab.Slots 9742248390922597694

MojoGrimoire.Elab.Slots.of 11467570549138540189

MojoGrimoire.Elab.Slots.isSlot 18344176028090889706

MojoGrimoire.Elab.diff 9653185907753345644

MojoGrimoire.Elab.indexUses 4517487327781981256

MojoGrimoire.Elab.uses 17564177023701465774

MojoGrimoire.Elab.usesList 16112673537691460534

MojoGrimoire.Elab.bindUses 2665625357283167084

MojoGrimoire.Elab.indexMoves 1333338254803555353

MojoGrimoire.Elab.moves 13214367939561891429

MojoGrimoire.Elab.movesList 4914062450941597876

MojoGrimoire.Elab.usesOpt 8395889635373146699

MojoGrimoire.Elab.locatedReads 16107331193765877326

MojoGrimoire.Elab.locatedUses 5169913935939359206

MojoGrimoire.Elab.defs 15792963959352742250

MojoGrimoire.Elab.usesStmt 7513554589399219413

MojoGrimoire.Elab.movesStmt 11690104048807208255

MojoGrimoire.Elab.dying 11874724822043756839

MojoGrimoire.Elab.needsDrop 8076625837927918720

MojoGrimoire.Elab.drops 2433257112413743789

MojoGrimoire.Elab.paramSlots 5809128010274488444

MojoGrimoire.Elab.declared 9882402170338847908

MojoGrimoire.Elab.declaredBlock 5222100513984947307
```
