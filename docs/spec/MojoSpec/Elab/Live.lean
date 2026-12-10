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
own last use. A field that the body assigns is a slot of its own too, in
any function: the value an assignment replaces dies at its last use, which
may lie before the assignment. A reference bound with `ref` is no slot: a
use of it is a use of every slot it may point into, while binding it is not
a use of a bare or field place it only locates, so an unused binding keeps
nothing alive; a subscript or `q^` on the way is read. A `mut`
parameter is live at every exit, since the caller reads it, and so is
each assigned part of one.

Validation forbids a declaration that hides a variable in scope, so a name
denotes one variable within its lexical scope. The slots that die after a
simple statement follow from the slots it uses, moves and defines (`dying`).
The destruction of values drops struct values, lists and arrays of them (`needsDrop`),
and hidden slots that must live as long as a reference into them.

:::readable MojoGrimoire.Elab.Slots MojoGrimoire.Elab.Slots.of MojoGrimoire.Elab.Slots.isSlot MojoGrimoire.Elab.Slots.defines MojoGrimoire.Elab.Slots.above MojoGrimoire.Elab.Slots.movesOf MojoGrimoire.Elab.transferSlots
*Definition: slots.* A slot is what the destruction of values destroys on its own. It is
a variable, except in `__deinit__`, where each field $`f` of `self` is
the slot $`\mathit{self}.f`, and so is each field of a `deinit` parameter
of another method. A field that a statement assigns is a slot of
its own too, unless it lies below a field of a variable that dies field
by field: the value an assignment replaces dies at its last use, which
may lie before the assignment. A use of a place touches the slot of its
variable, through any $`p\,\hat{}` on the way, and every assigned part
that holds the place or lies in it; in `__deinit__`, a use of $`\mathit{self}.f.\ldots` touches
$`\mathit{self}.f`, and a use of `self` itself touches every field. A
place is a slot when transferring it or assigning to it moves or defines
it: a variable, other than `self` in `__deinit__`, a field of `self`
there, or an assigned part. An assignment defines the slot and the parts
below it, and, while it writes a proper part, the slot of the variable and
the parts above the part stay live; a field of a variable that dies field
by field has no slot above it. A transfer of a slot moves the slot
and the parts below it away. A
reference is no slot: a use of it touches every slot it may point into, so
that their values live as long as it is used. A reference also records the
places it may point into, with each reference among them replaced by its
own, so that a value built in place can be told apart from them. The `mut`
parameters whose
values are dropped, `self` among them, are kept: the caller reads them once
the function returns; so is each assigned part of one, and of an `out`
parameter.
:::

:::readable MojoGrimoire.Elab.placeOverlaps MojoGrimoire.Elab.belowPlace MojoGrimoire.Elab.belowPlace_self MojoGrimoire.Elab.Slots.partsUnder MojoGrimoire.Elab.Slots.isPart MojoGrimoire.Elab.slotPlace MojoGrimoire.Elab.underAny MojoGrimoire.Elab.mustWrite MojoGrimoire.Elab.retained MojoGrimoire.Elab.outerOnly MojoGrimoire.Elab.outerOnly_nil MojoGrimoire.Elab.not_mem_outerOnly MojoGrimoire.Elab.mem_of_mem_outerOnly MojoGrimoire.Elab.outerOnly_filter_var MojoGrimoire.Elab.outerOnly_filter_var_mem MojoGrimoire.Elab.outerOnly_filter_singleton
*Definition: parts, overlaps and retention.* Two places overlap when
their roots are the same and one path is a prefix of the other; a place
lies strictly below another when its path is longer, with the same root,
and the other's path is a prefix of it; no place lies below itself. The
assigned parts under a variable are those whose root is the variable, and
a place is one of the assigned parts when transferring or assigning to it
can make it a slot of its own. A destroyed place covers the assigned
parts it holds: a slot that such a place holds dies with it (`underAny`).
The slots a statement assigns on every later path, and the slots a block
assigns on every path to its end or to the slots a path reaches when it
leaves, are `mustWrite` and `mustWriteBlock`; a block assigns the union of
what each statement assigns on every path. A defined part whose value is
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
assignment to a part of a slot, such as an element, uses the
slot that holds it, and one to an assigned part uses the variable and the
parts above it; one through a reference uses the slots it may point
into. A declaration or an assignment defines the slot and the assigned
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

:::readable MojoGrimoire.Elab.needsDrop
*Definition: values that are dropped.* Only values of struct type, and
lists and arrays of values that are dropped. Values of $`\mathsf{Int}`,
$`\mathsf{Bool}`, string and $`\mathsf{None}` type have no destruction a
program can observe.
:::

:::readable MojoGrimoire.Elab.drops
*Definition: drops.* The `drop` statements for a set of slots, in the
order of the slots the function owns, which is the order in which Mojo destroys values that die at once: its `var` parameters, then its
local variables, each the last declared first, with the assigned parts
of each right after it in field order; in `__deinit__`, the fields
of `self` in their order. A slot the function does not own, such as a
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

```pins
MojoGrimoire.Elab.Slots 15078408340661804041

MojoGrimoire.Elab.Slots.of 3997101984867159530

MojoGrimoire.Elab.Slots.isSlot 15448038407507786399

MojoGrimoire.Elab.diff 9653185907753345644

MojoGrimoire.Elab.indexUses 14464343417301852765

MojoGrimoire.Elab.uses 8094126782108446084

MojoGrimoire.Elab.usesList 10891754574931790188

MojoGrimoire.Elab.bindUses 2665625357283167084

MojoGrimoire.Elab.indexMoves 8020394174768012468

MojoGrimoire.Elab.moves 8104084510175613443

MojoGrimoire.Elab.movesList 6130378211936987759

MojoGrimoire.Elab.usesOpt 8395889635373146699

MojoGrimoire.Elab.locatedReads 16107331193765877326

MojoGrimoire.Elab.locatedUses 5169913935939359206

MojoGrimoire.Elab.defs 16103854221186009849

MojoGrimoire.Elab.usesStmt 1435664979958872605

MojoGrimoire.Elab.movesStmt 11690104048807208255

MojoGrimoire.Elab.dying 13780916194952161084

MojoGrimoire.Elab.needsDrop 8076625837927918720

MojoGrimoire.Elab.drops 11491408302026872188

MojoGrimoire.Elab.paramSlots 5809128010274488444

MojoGrimoire.Elab.declared 1096437878148220881

MojoGrimoire.Elab.declaredBlock 14465889959325508622

MojoGrimoire.Elab.Slots.defines 12397241303956198711

MojoGrimoire.Elab.Slots.above 10832299982082033801

MojoGrimoire.Elab.Slots.movesOf 2118818529561132888

MojoGrimoire.Elab.transferSlots 8778925992873147584

MojoGrimoire.Elab.placeOverlaps 907862572025812476

MojoGrimoire.Elab.belowPlace 11106194724179071466

MojoGrimoire.Elab.belowPlace_self 6694210611469408662

MojoGrimoire.Elab.Slots.partsUnder 2990708345728915145

MojoGrimoire.Elab.Slots.isPart 14902581057575938364

MojoGrimoire.Elab.slotPlace 1581089977227036838

MojoGrimoire.Elab.underAny 10749958326494187204

MojoGrimoire.Elab.mustWrite 14938745961813638291

MojoGrimoire.Elab.retained 4553045776380640222

MojoGrimoire.Elab.outerOnly 10086319871331767402

MojoGrimoire.Elab.outerOnly_nil 2564235999914645708

MojoGrimoire.Elab.not_mem_outerOnly 10516053079755663141

MojoGrimoire.Elab.mem_of_mem_outerOnly 8519419115161145750

MojoGrimoire.Elab.outerOnly_filter_var 8121692755134364345

MojoGrimoire.Elab.outerOnly_filter_var_mem 1392088548168054463

MojoGrimoire.Elab.outerOnly_filter_singleton 16821000928041326563

MojoGrimoire.Elab.paramParts 15140909143938414016
```
