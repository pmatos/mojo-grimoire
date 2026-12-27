import VersoManual
import MojoGrimoire.Parse.WholeDeaths
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Structs that die whole before a store" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.Fields MojoGrimoire.Parse.fieldPath? MojoGrimoire.Parse.placeTouches MojoGrimoire.Parse.exprTouches MojoGrimoire.Parse.listTouches
*Definition: the parts that a statement touches.* A part of a struct is named by the fields that lead to it. An
expression touches the parts that it reads, and those that it moves out with `^`, which are told apart.
:::

:::readable MojoGrimoire.Parse.Need MojoGrimoire.Parse.Need.meets MojoGrimoire.Parse.Holder MojoGrimoire.Parse.Holder.whole MojoGrimoire.Parse.joinNeeds MojoGrimoire.Parse.Holder.beforeUses MojoGrimoire.Parse.Holder.beforeStore MojoGrimoire.Parse.isMarker MojoGrimoire.Parse.Holder.before MojoGrimoire.Parse.Holder.beforeBlock
*Definition: what is still needed.* Read backwards, a body tells at each point which parts of a variable are needed later. Any use of a
part needs the whole struct, since it dies after its last use, but a move needs only what it moves. A store into a part
needs nothing of the old part. When something after it needs the part or what holds it, the rest is needed as before. When nothing does,
the new part must die with the struct, and then all of the struct is needed. In a method that takes `deinit self` each field counts alone.
A loop is read three times, since what one round needs, the round before it must keep. A loop inside it is read once each time (`inLoop`).
:::

:::readable MojoGrimoire.Parse.Holding MojoGrimoire.Parse.Holding.afterUses MojoGrimoire.Parse.Holder.heldAfter MojoGrimoire.Parse.Holder.heldBlock
*Definition: what a struct holds.* Read forwards, a body tells which parts of the struct have a value: all but those moved out, or, after the struct was
given away, those stored since. Where two ways meet that differ in this, nothing is known.
:::

:::readable MojoGrimoire.Parse.partlyCall MojoGrimoire.Parse.Holder.storedNext MojoGrimoire.Parse.Holder.death MojoGrimoire.Parse.Holder.endIn MojoGrimoire.Parse.Holder.endBlock
*Rule: a struct dies whole before a store.* A struct dies right after the last statement that uses it when nothing needs it
after that and the next statement that names it stores into one of its parts:

```
q.a = T(5)   # the old `q` dies whole before this line
take(q.a^)   # and nothing uses `q` afterwards
```

It must hold all of its parts there. If it was only stored in parts since it had no value, it cannot die whole, which is
`partiallyDestroyed` if the program can get there. Where a condition leads to such a store on one way only, the struct dies at the start of both ways.
In a loop, a struct from outside does not die so.
:::

:::readable MojoGrimoire.Parse.Holder.wholes MojoGrimoire.Parse.storesIn MojoGrimoire.Parse.storesInBlock MojoGrimoire.Parse.refersTo MojoGrimoire.Parse.refersToIn MojoGrimoire.Parse.withWholeDeaths
*Definition: the structs that can die so.* They are the variables of a body, its `var` and `deinit` parameters, and their
fields, when the type is a struct with more than one field and no `__deinit__`, and a statement stores into one of the
fields. An outer struct comes before an inner one. A variable with a reference to it is left out, since the
reference may use it later.
:::

```pins
MojoGrimoire.Parse.Fields 10326314112919280045

MojoGrimoire.Parse.fieldPath? 5884691107737554509

MojoGrimoire.Parse.placeTouches 1330132531528960058

MojoGrimoire.Parse.exprTouches 5247270872522255735

MojoGrimoire.Parse.listTouches 16605099974032573783

MojoGrimoire.Parse.Need 9003750758659866690

MojoGrimoire.Parse.Need.meets 16932329674418787243

MojoGrimoire.Parse.Holder 10104852954416165461

MojoGrimoire.Parse.Holder.whole 8066143599971331111

MojoGrimoire.Parse.joinNeeds 3130465537197599434

MojoGrimoire.Parse.Holder.beforeUses 16128957140629747893

MojoGrimoire.Parse.Holder.beforeStore 7716965104973498577

MojoGrimoire.Parse.isMarker 1549397769897206654

MojoGrimoire.Parse.Holder.before 12352800648069447897

MojoGrimoire.Parse.Holder.beforeBlock 7018580835795547072

MojoGrimoire.Parse.Holding 6339255883662050835

MojoGrimoire.Parse.Holding.afterUses 4807903260129954589

MojoGrimoire.Parse.Holder.heldAfter 176375210759643854

MojoGrimoire.Parse.Holder.heldBlock 13443976572076364778

MojoGrimoire.Parse.Holder.storedNext 10356629809406102727

MojoGrimoire.Parse.partlyCall 16195698670425642538

MojoGrimoire.Parse.Holder.death 16317289958436808924

MojoGrimoire.Parse.Holder.endIn 2260744743602986700

MojoGrimoire.Parse.Holder.endBlock 15790120540468238998

MojoGrimoire.Parse.Holder.wholes 7781019732012475421

MojoGrimoire.Parse.storesIn 9376650774161582663

MojoGrimoire.Parse.storesInBlock 17017041808933427495

MojoGrimoire.Parse.refersTo 3766680806969897662

MojoGrimoire.Parse.refersToIn 11918053883220564768

MojoGrimoire.Parse.withWholeDeaths 2320557882800272832
```
