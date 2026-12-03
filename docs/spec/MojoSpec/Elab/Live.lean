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

:::moduleDocs (fingerprint := "9708767544921149178")
:::

:::readable MojoGrimoire.Elab.Slots MojoGrimoire.Elab.Slots.of MojoGrimoire.Elab.Slots.isSlot (fingerprint := "11090298367741844362")
*Definition: slots.* A slot is what elaboration destroys on its own. It is
a variable, except in `__deinit__`, where each field $`f` of `self` is
the slot $`\mathit{self}.f`. A use of a place touches the slot of its
variable, through any $`p\,\hat{}` on the way; in `__deinit__`, a use of $`\mathit{self}.f.\ldots` touches
$`\mathit{self}.f`, and a use of `self` itself touches every field. A
place is a whole slot when transferring it or assigning to it moves or
defines the slot: a variable, other than `self` in `__deinit__`, or a
field of `self` there. A
reference is no slot: a use of it touches every slot it may point into, so
that their values live as long as it is used. The `mut` parameters whose
values are dropped, `self` among them, are kept: the caller reads them once
the function returns (#251).
:::

:::readable MojoGrimoire.Elab.diff (fingerprint := "9653185907753345644")
*Definition: sets of slots.* Sets of slots are lists without repeats, kept
in the order they are found. Their union $`A \cup B` is the checker's;
$`A \setminus B` keeps the slots of $`A` not in $`B`.
:::

:::readable MojoGrimoire.Elab.indexUses MojoGrimoire.Elab.uses MojoGrimoire.Elab.usesList (fingerprint := "15600367691513956484")
*Definition: uses.* An expression uses the slots of every place it reads,
copies, transfers or calls a method on, the slots its index expressions
use, and those of its arguments. A use of an element of a list or an
array uses the slot of the list or array. A temporary,
$`\mathsf{temp}~x := e`, uses the hidden variable $`x` and what $`e`
uses, and moves what $`e` moves.
:::

:::readable MojoGrimoire.Elab.indexMoves MojoGrimoire.Elab.moves MojoGrimoire.Elab.movesList (fingerprint := "18234129964632883384")
*Definition: moves.* An expression moves away the whole slots it
transfers with `^`. Transferring a part of a slot does not move the slot:
the slot may still hold a value to destroy. With `partsOnly` set, the
same walk finds the slots from which only a part was transferred. An ASAP
drop of such a slot must check whether the last live field moved away.
Moves inside index expressions
count too. A method that takes `var self` on $`p\,\hat{}` consumes $`p`,
which the expression alone does not show: elaboration finds it with the
method's signature.
:::

:::readable MojoGrimoire.Elab.usesOpt (fingerprint := "8395889635373146699")
*Definition: uses of an optional expression.* None when it is absent.
:::

:::readable MojoGrimoire.Elab.liveStmt MojoGrimoire.Elab.liveBlock (fingerprint := "15533208919943817833")
*Definition: liveness.* A slot is live at a point when a path from there
uses it before defining it again. Liveness runs backwards:

- a declaration, with or without an initial value, or an assignment to a
  whole slot, defines the slot, so it is live before only if the value
  uses it;
- an assignment to a part of a slot uses the slot;
- a `ref` binding, an expression, a discard $`\_ = e` or a `print`
  uses what its expressions use;
- before an `if`, the slots its test uses and those live at the start of
  either branch are live;
- before a `while`, the slots its test uses, those live after it, and those
  live at the start of its body when those two are live at its end;
- before a `return`, the slots its value uses and the kept slots.

For the loop, one pass through the body gives the fixed point: the body's
liveness keeps each slot live after it, or removes it, or adds it, whatever
else is live, so a second pass adds nothing.
:::

:::readable MojoGrimoire.Elab.defs MojoGrimoire.Elab.usesStmt MojoGrimoire.Elab.movesStmt MojoGrimoire.Elab.dying (fingerprint := "5962777397871869413")
*Definition: what dies at a simple statement.* A declaration, `ref`
binding, assignment, expression, discard or `print` uses, moves and defines slots as its parts do; an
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

:::readable MojoGrimoire.Elab.needsDrop (fingerprint := "8076625837927918720")
*Definition: values that are dropped.* Only values of struct type, and
lists and arrays of values that are dropped. Values of $`\mathsf{Int}`,
$`\mathsf{Bool}`, string and $`\mathsf{None}` type have no destruction a
program can observe.
:::

:::readable MojoGrimoire.Elab.drops (fingerprint := "2433257112413743789")
*Definition: drops.* The `drop` statements for a set of slots, in the
order of the slots the function owns, which is the order in which the
compiler destroys values that die at once: its `var` parameters, then its
local variables, each the last declared first; in `__deinit__`, the fields
of `self` in their order. A slot the function does not own, such as a
borrowed parameter, is never dropped. A guard selects the slots that
need `dropIfPresent`. Each such statement checks whether its slot still
holds a value.
:::

:::readable MojoGrimoire.Elab.paramSlots (fingerprint := "5809128010274488444")
*Definition: parameter slots.* The slots of the parameters of given
conventions whose values are dropped, in declaration order: the `mut`
ones are the kept slots, and the `var` and `mut` ones are those a function
owns on entry.
:::

:::readable MojoGrimoire.Elab.declared MojoGrimoire.Elab.declaredBlock (fingerprint := "10157841431465849402")
*Definition: local variables.* The variables of a type whose values are
dropped and the hidden variables allocated for temporary origins,
in declaration order, each once. Variables of sibling blocks may share a
name, and then share a slot, since neither is live in the other.
:::
