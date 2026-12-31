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

:::readable MojoGrimoire.Elab.Ctx MojoGrimoire.Elab.Ctx.ownedAfter MojoGrimoire.Elab.Ctx.valueOf MojoGrimoire.Elab.Ctx.stored MojoGrimoire.Elab.Ctx.bound MojoGrimoire.Elab.Ctx.valueOf_sl MojoGrimoire.Elab.Ctx.plain MojoGrimoire.Elab.Ctx.plain_prog MojoGrimoire.Elab.Ctx.plain_sl MojoGrimoire.Elab.Ctx.plain_owned MojoGrimoire.Elab.Ctx.plain_env MojoGrimoire.Elab.Ctx.plain_eq MojoGrimoire.Elab.Ctx.inTurn MojoGrimoire.Elab.locOperand MojoGrimoire.Elab.loadPlaces MojoGrimoire.Elab.leaves MojoGrimoire.Elab.leavesList MojoGrimoire.Elab.literalLeaves MojoGrimoire.Elab.literalReads MojoGrimoire.Elab.directOf MojoGrimoire.Elab.opKeep MojoGrimoire.Elab.directArgs MojoGrimoire.Elab.placeUses MojoGrimoire.Elab.opDrops MojoGrimoire.Elab.splitPost MojoGrimoire.Elab.withDropsOf
*Definition: what an operation destroys.* Inside a function, the destruction of values
knows the program, the slots, the slots the function owns in the order they
die, the types of the variables declared so far, and the slots of its
parameters, with their assigned parts. Where a name is declared more than
once, the slots it stands for take the place of the declaration in scope in that
order (`Ctx.ownedAfter`), and a variable that takes a copy out of the hidden tuple of a pattern dies after
the tuple (`takenAfter`). An operation uses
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
are evaluated and until it is built: a place's slot, also where the place is transferred, the slots a call,
of a method too, that returns a reference points into, those that the getter of a
subscript read late reads, those that a marked element of an `Int` reads
through its base and its index, and those that a literal among the
elements reads, at any depth (`leaves`). So does a literal that fills a hidden
variable (`literalLeaves`). A literal of which a list
or an array type is expected, as the value of a declaration, a
typed discard, an assignment or a `return` (`Ctx.valueOf`), builds each literal among its
elements in its turn instead (`Ctx.inTurn`), $`[e]_{\mathsf{Int}}`
included, but no value that a call of its type makes (`isWrittenLiteral`): such an inner literal is an operation of its own, which
destroys what it last uses once it is built, while what the later
elements use stays live. An operation among those elements builds its own
literals once it reads them (`Ctx.plain`), in a context the same in all
else, and the same context where no literal stands. A wrapped literal
(`wrapLiteral`) is a literal other than a scalar one of an $`\mathsf{Int}`;
its own read places die once it is built, unless the operands read after
it still use them, as `MojoGrimoire.Elab.LoadUses` says. When the literal
supplies a returned reference, its source lives until the call copies it,
and the hidden slot holding that copy lives through the reference's last use.
A subscript of a
struct that Mojo reads late (`lateGetter`) whose getter returns a
reference uses, as any call that returns one, what the reference points
into; one whose getter returns a value uses nothing directly, since its
getter, called once the operands are read, destroys what it last uses. The places among a late getter's arguments live until its getter
is called (`placeUses`), and it reads them then (`loadPlaces`,
`directOf`), but those of an argument that it builds in its turn, which
reads them as it is built (`lateArgs`): in `two(md[gdd[dv]], peek(dv))`, where the
getter of `md` takes its index `ref`, `dv` dies after `peek(dv)`, before
the getter of `md` is called. Its other operands
are operations of their own. Given the slots live once it is done, the
slots it uses by value and nowhere later die once its operands are read,
in the order they are read; those it uses by reference and nowhere later
die once it is done, in the order of the owned slots: the parameters
among them, with their assigned parts, before the temporaries that a call
borrows, and the local variables after them (`splitPost`). Its operands are
evaluated with those slots, and the ones it reads, live after them, and the
assigned parts of a slot that dies at the operation, which must be whole to
die. An
operation that destroys nothing is left unwrapped. An operand read once
it is done keeps alive what a call's reference points into, and for a
subscript read late only that. The slots that a list
of operands read by reference uses directly are the union of theirs.
:::

:::readable MojoGrimoire.Elab.receiverOperand
*Definition: the receiver of a method call.* The receiver is an operand of
the call only when the call evaluates it (`receiverEvaluated`), and when it does more than look at a pointer to any
origin.
:::

:::readable MojoGrimoire.Elab.consumedSlot MojoGrimoire.Elab.transferredArgs MojoGrimoire.Elab.literalMoved MojoGrimoire.Elab.consumedIn MojoGrimoire.Elab.consumedList MojoGrimoire.Elab.consumedIndex MojoGrimoire.Elab.transferredIn MojoGrimoire.Elab.partlyMoved
*Definition: consumed receivers and arguments.* A method call on $`q\,\hat{}`, where
$`q` is a whole slot and the method takes `var self` or `deinit self`,
consumes $`q`: it moves the value away, and a `var self` method destroys
it. A call whose `var` or `deinit` argument is $`q\,\hat{}` consumes $`q`
once its arguments have been read
(`transferredArgs`), and so does a literal the transfers among its elements (`literalMoved`). An expression consumes the slots that the method calls in it consume, at any depth, also inside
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

:::readable MojoGrimoire.Elab.Elaborated MojoGrimoire.Elab.endDrops MojoGrimoire.Elab.Elaborated.op MojoGrimoire.Elab.Elaborated.opAt
*Definition: the explicit form.* An explicit expression, or list of
operands, with the slots the input uses, the owners it transfers in whole or
in part, and the slots the explicit form destroys. An explicit operation is wrapped with what it
destroys once its operands are read and once it is done, the parameters
before the temporaries that a call borrows and the local variables after
them, and destroys those slots before the ones its operands destroy. At
the top of a statement, the local variables, and the parameters that a
reference it returns may point into, are left to the statement; those
parameters die after the statement's other values, once it has read the
reference. A call that returns a reference leaves to the statement only what
the reference may point into: the other local variables die once the call is
done, before the statement copies what the reference refers to. When the store
makes a bit copy last (`Ctx.stored`), or the statement binds the reference with
`ref` and copies nothing (`Ctx.bound`), the call leaves all of them to the
statement. A value with a pointer that the operation takes at its last use dies
once the operands are read, not when the operation is done (`givenLast`). The hidden variables of the temporaries made in its operands
die with the temporaries that a call borrows, the last made first.
:::

```pins
MojoGrimoire.Elab.Elaborated 866661503174140629

MojoGrimoire.Elab.Elaborated.op 7459052283942305576

MojoGrimoire.Elab.Elaborated.opAt 11431344687661168388

MojoGrimoire.Elab.Ctx 14373941751466331731

MojoGrimoire.Elab.locOperand 2673416528267241083

MojoGrimoire.Elab.loadPlaces 17780275388404167330

MojoGrimoire.Elab.leaves 13481042077148391863

MojoGrimoire.Elab.leavesList 508832804206510711

MojoGrimoire.Elab.literalLeaves 11671113684860714284

MojoGrimoire.Elab.literalReads 12394136027073361467

MojoGrimoire.Elab.directOf 14488826858152209500

MojoGrimoire.Elab.opKeep 506968481031483687

MojoGrimoire.Elab.directArgs 18047677680319064307

MojoGrimoire.Elab.placeUses 13219253727295464376

MojoGrimoire.Elab.opDrops 13939496199142467027

MojoGrimoire.Elab.splitPost 10399659458098377259

MojoGrimoire.Elab.withDropsOf 7062145776606953891

MojoGrimoire.Elab.consumedSlot 16193983608653654606

MojoGrimoire.Elab.transferredArgs 13384658286415073616

MojoGrimoire.Elab.consumedIn 16021758888814689176

MojoGrimoire.Elab.consumedList 16821857769401799096

MojoGrimoire.Elab.consumedIndex 17592459812062364326

MojoGrimoire.Elab.transferredIn 7801572222889632922

MojoGrimoire.Elab.partlyMoved 17698338459607962846

MojoGrimoire.Elab.withDropsOf_empty 16245313163217767897

MojoGrimoire.Elab.withDropsOf_nonempty 13771886235693933350

MojoGrimoire.Elab.receiverOperand 5107626577426179194

MojoGrimoire.Elab.Ctx.valueOf 8967575192463531101

MojoGrimoire.Elab.Ctx.plain 2462774590022725337

MojoGrimoire.Elab.Ctx.inTurn 4072709577083467902

MojoGrimoire.Elab.Ctx.plain_prog 1085395654927924553

MojoGrimoire.Elab.Ctx.plain_sl 12529742368189455680

MojoGrimoire.Elab.Ctx.plain_owned 12586899242685603474

MojoGrimoire.Elab.Ctx.plain_env 1189016877216955008

MojoGrimoire.Elab.Ctx.plain_eq 3365517562938236911

MojoGrimoire.Elab.Ctx.valueOf_sl 12899233688166702449

MojoGrimoire.Elab.literalMoved 6428830715317314853

MojoGrimoire.Elab.Ctx.ownedAfter 3894157214799507168

MojoGrimoire.Elab.Ctx.stored 732555023207181775

MojoGrimoire.Elab.Ctx.bound 9285442180369127840

MojoGrimoire.Elab.endDrops 15409475985423480295
```
