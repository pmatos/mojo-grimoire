import VersoManual
import MojoGrimoire.Elab.Operands
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Elab.Operands`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "What an operation destroys: readable blocks" =>

:::moduleDocs
:::

What an operation of an explicit expression destroys, for
`MojoGrimoire.Elab.Elaborate`. An operation uses directly the slots of the
places among its operands, by value or by reference, and those that a call
returning a reference points into; a subscript that Mojo reads late uses
the places among its getter's arguments until its getter is called
(`MojoGrimoire.Elab.Late`). Given the slots live once it is done, those it
uses by value and nowhere later die once its operands are read, and those
it uses by reference once it is done. A method call that takes `var self`
or `deinit self` on `q^` consumes `q`, and so does a call whose `var` or
`deinit` argument is `q^`, after the arguments' getters, so nothing
destroys `q`.

:::readable MojoGrimoire.Elab.Ctx MojoGrimoire.Elab.Ctx.valueOf MojoGrimoire.Elab.Ctx.plain MojoGrimoire.Elab.Ctx.plain_prog MojoGrimoire.Elab.Ctx.plain_sl MojoGrimoire.Elab.Ctx.plain_owned MojoGrimoire.Elab.Ctx.plain_env MojoGrimoire.Elab.Ctx.plain_eq MojoGrimoire.Elab.Ctx.inTurn MojoGrimoire.Elab.locOperand MojoGrimoire.Elab.loadPlaces MojoGrimoire.Elab.leaves MojoGrimoire.Elab.leavesList MojoGrimoire.Elab.literalReads MojoGrimoire.Elab.wrapLiteral MojoGrimoire.Elab.plainRank MojoGrimoire.Elab.loadRank MojoGrimoire.Elab.loadUses MojoGrimoire.Elab.laterLoadUses MojoGrimoire.Elab.firstLoadUses MojoGrimoire.Elab.argLoads MojoGrimoire.Elab.lateUses MojoGrimoire.Elab.directOf MojoGrimoire.Elab.opKeep MojoGrimoire.Elab.directArgs MojoGrimoire.Elab.placeUses MojoGrimoire.Elab.opDrops MojoGrimoire.Elab.splitPost MojoGrimoire.Elab.withDropsOf
*Definition: what an operation destroys.* Inside a function, the destruction of values
knows the program, the slots, the slots the function owns in the order they
die, the types of the variables declared so far, and the slots of its
parameters, with their assigned parts. An operation uses
directly the slots of the places among its operands, and, by reference,
the slots that a call returning a reference passed by reference points
into, so that they outlive it: `len(first(xs))` destroys `xs` once `len`
is done. The index expressions of a place are evaluated before the place
is read, so a value whose last use is in one dies there. By value, it uses the owned slots that such a call read
by value points into, in the order of
the owned slots, since Mojo reads the reference only once every operand
is evaluated. A literal $`[e]_{\mathsf{Int}}` uses what $`e` uses, by
value, since Mojo reads it as it reads $`e`. A literal that is not of
that type reads its elements' places once every operand of its operation
is read (`literalReads`), so they stay live while the operands after it
are evaluated and until it is built: a place's slot, or the slots a call
that returns a reference points into, and those that a literal among the
elements reads, at any depth (`leaves`). A literal of which a list
or an array type is expected, as the value of a declaration, a
typed discard, an assignment or a `return` (`Ctx.valueOf`), builds each literal among its
elements in its turn instead (`Ctx.inTurn`), $`[e]_{\mathsf{Int}}`
included: such an inner literal is an operation of its own, which
destroys what it last uses once it is built, while what the later
elements use stays live. An operation among those elements builds its own
literals once it reads them (`Ctx.plain`), in a context the same in all
else, and the same context where no literal stands. A wrapped literal
(`wrapLiteral`) is a literal other than a scalar one of an $`\mathsf{Int}`;
its own read places die once it is built, unless the operands read after
it still use them (`laterLoadUses`), or the call that reads it as an
argument reads places of theirs at its load (`argLoads`). The first
operand of an operator keeps its own places until it is read, also where
the second is read before it (`firstLoadUses`). `loadRank` orders those reads as an
operation reads its operands, the getters and the literals first, in
operand order, the other operands next, and the transfers last; a
literal of one $`\mathsf{Int}` counts as its element (`plainRank`), and
`loadUses` gives the places each operand reads at load. When the literal
supplies a returned reference, its source lives until the call copies it,
and the hidden slot holding that copy lives through the reference's last use.
A subscript of a
struct that Mojo reads late (`lateGetter`) whose getter returns a
reference uses, as any call that returns one, what the reference points
into; one whose getter returns a value uses nothing directly, since its
getter, called once the operands are read, destroys what it last uses. The places among a late getter's arguments live until its getter
is called (`placeUses`). Those of the getters called after a getter, and
those that a literal built after it reads, live through its call
(`lateUses`). Its other operands
are operations of their own. Given the slots live once it is done, the
slots it uses by value and nowhere later die once its operands are read,
in the order they are read; those it uses by reference and nowhere later
die once it is done, in the order of the owned slots: the parameters
among them, with their assigned parts, before the temporaries that a call
borrows, and the local variables after them (`splitPost`). Its operands are
evaluated with those slots, and the ones it reads, live after them. An
operation that destroys nothing is left unwrapped. An operand read once
it is done keeps alive what a call's reference points into, and for a
subscript read late only that. The slots that a list
of operands read by reference uses directly are the union of theirs.
:::

:::readable MojoGrimoire.Elab.receiverOperand
*Definition: the receiver of a method call.* The receiver is an operand of
the call only when the call evaluates it (`receiverEvaluated`).
:::

:::readable MojoGrimoire.Elab.consumedSlot MojoGrimoire.Elab.transferredArgs MojoGrimoire.Elab.consumedIn MojoGrimoire.Elab.consumedList MojoGrimoire.Elab.consumedIndex MojoGrimoire.Elab.transferredIn MojoGrimoire.Elab.partlyMoved
*Definition: consumed receivers and arguments.* A method call on $`q\,\hat{}`, where
$`q` is a whole slot and the method takes `var self` or `deinit self`,
consumes $`q`: it moves the value away, and a `var self` method destroys
it. A call whose `var` or `deinit` argument is $`q\,\hat{}` consumes $`q`
once its arguments have been read
(`transferredArgs`). An expression consumes the slots that the method calls in it consume, at any depth, also inside
an index expression, the argument of $`\mathsf{List}[u](e)`, or the value
of a temporary. With `partsOnly` set, the walk collects the owners of
receivers consumed through a proper part. The transfer set includes
explicit moves and consuming receivers, including moves of proper parts. A statement that transfers a
field or passes it to a consuming method uses `partlyMoved` to decide
which enclosing slots need conditional cleanup. An enclosing assigned
part can be empty even when the moved field has its own slot. This
happens when the field was the only one filled after the part moved
whole.
:::

:::readable MojoGrimoire.Elab.withDropsOf_empty MojoGrimoire.Elab.withDropsOf_nonempty
*Lemma.* A release with nothing to release is the place read itself, and one with at least one place is that release around it.
:::

:::readable MojoGrimoire.Elab.Elaborated MojoGrimoire.Elab.Elaborated.op MojoGrimoire.Elab.Elaborated.opAt
*Definition: the explicit form.* An explicit expression, or list of
operands, with the slots the input uses, the owners it transfers in whole or
in part, and the slots the explicit form destroys. An explicit operation is wrapped with what it
destroys once its operands are read and once it is done, the parameters
before the temporaries that a call borrows and the local variables after
them, and destroys those slots before the ones its operands destroy. At
the top of a statement, the local variables, and the parameters that a
reference it returns may point into, are left to the statement; those
parameters die after the statement's other values, once it has read the
reference. The hidden variables of the temporaries made in its operands
die with the temporaries that a call borrows, the last made first.
:::

```pins
MojoGrimoire.Elab.Elaborated 866661503174140629

MojoGrimoire.Elab.Elaborated.op 1829454639604676203

MojoGrimoire.Elab.Elaborated.opAt 4816382950314212698

MojoGrimoire.Elab.Ctx 1540719505571266329

MojoGrimoire.Elab.locOperand 7020077843672299932

MojoGrimoire.Elab.loadPlaces 11521836805080161322

MojoGrimoire.Elab.leaves 14434677367085417397

MojoGrimoire.Elab.leavesList 6835056094732959290

MojoGrimoire.Elab.literalReads 325146575586955792

MojoGrimoire.Elab.wrapLiteral 7099676819568300528

MojoGrimoire.Elab.loadRank 14423230737087507911

MojoGrimoire.Elab.loadUses 614122755133288272

MojoGrimoire.Elab.laterLoadUses 3644563916089970316

MojoGrimoire.Elab.firstLoadUses 6146366125068454385

MojoGrimoire.Elab.argLoads 18169664419379264593

MojoGrimoire.Elab.directOf 10899333032273331747

MojoGrimoire.Elab.opKeep 17797474533987988455

MojoGrimoire.Elab.directArgs 16590205999562096091

MojoGrimoire.Elab.placeUses 1956601739605173236

MojoGrimoire.Elab.opDrops 16749124000995550216

MojoGrimoire.Elab.splitPost 1772963807828366225

MojoGrimoire.Elab.withDropsOf 11867795796915140270

MojoGrimoire.Elab.consumedSlot 11935821371939974234

MojoGrimoire.Elab.transferredArgs 9998243137387570929

MojoGrimoire.Elab.consumedIn 3583575260539791602

MojoGrimoire.Elab.consumedList 16079611087709095599

MojoGrimoire.Elab.consumedIndex 11867773792835444214

MojoGrimoire.Elab.transferredIn 14089099868389676054

MojoGrimoire.Elab.partlyMoved 8169750709689266891

MojoGrimoire.Elab.withDropsOf_empty 16245313163217767897

MojoGrimoire.Elab.withDropsOf_nonempty 13771886235693933350

MojoGrimoire.Elab.receiverOperand 6841523309441393288

MojoGrimoire.Elab.Ctx.valueOf 14718816445572512530

MojoGrimoire.Elab.Ctx.plain 15293970208640296626

MojoGrimoire.Elab.Ctx.inTurn 12873594569898760094

MojoGrimoire.Elab.Ctx.plain_prog 1085395654927924553

MojoGrimoire.Elab.Ctx.plain_sl 12529742368189455680

MojoGrimoire.Elab.Ctx.plain_owned 12586899242685603474

MojoGrimoire.Elab.Ctx.plain_env 1189016877216955008

MojoGrimoire.Elab.Ctx.plain_eq 3365517562938236911

MojoGrimoire.Elab.plainRank 4810062070080193593

MojoGrimoire.Elab.lateUses 1992672708096596675
```
