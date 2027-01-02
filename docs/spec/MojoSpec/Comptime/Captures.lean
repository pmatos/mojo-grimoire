import VersoManual
import MojoGrimoire.Comptime.Captures
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "What a function inside another uses: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.nameInFile
*Rule: functions inside those of another file.* A function that is declared
inside a function belongs to the same file. In another file than the main one,
the errors of its paths count only if something that is reached calls it or uses
it as a value, as for every function there.
:::

:::readable MojoGrimoire.Comptime.headNames MojoGrimoire.Comptime.clauseNames MojoGrimoire.Comptime.placeUses MojoGrimoire.Comptime.exprUses MojoGrimoire.Comptime.usesIn MojoGrimoire.Comptime.stmtUses MojoGrimoire.Comptime.blockUses
*Definition: the variables that a body uses.* They are the names in its text
that it does not declare before, in the order of their first use. A use in a
function inside the body counts, and so does one that never runs. The names of
its parameters, those in brackets too, are its own, and so are those that a comprehension binds, within it.
:::

:::readable MojoGrimoire.Comptime.Hold MojoGrimoire.Comptime.bindingOf MojoGrimoire.Comptime.holdOf
*Definition: what may be done with a variable.* A variable, a `var` parameter
and a `mut` one are owned: they can be changed and moved away. A part of one,
what a `ref` name stands for, and the receiver of a method with `mut self` can be
changed only, and so can the closure itself in its body. A parameter that is only read, the variable of a loop over the
elements of a collection, and every part of these can only be read.
:::

:::readable MojoGrimoire.Comptime.referredPlace
*Definition: the variable behind a name.* A reference to what a `ref` name stands
for is one to the variable that it was made from.
:::

:::readable MojoGrimoire.Comptime.closuresIn
*Definition: the closures that a value holds.* A closure holds itself. A list, an
array, a tuple or a struct holds those of its elements or its fields.
:::

```pins
MojoGrimoire.Comptime.headNames 13450019100236305320

MojoGrimoire.Comptime.placeUses 1072062290750973148

MojoGrimoire.Comptime.exprUses 13248422341354694408

MojoGrimoire.Comptime.usesIn 5787242433689903593

MojoGrimoire.Comptime.stmtUses 206517081373446948

MojoGrimoire.Comptime.blockUses 2832269132585528047

MojoGrimoire.Comptime.Hold 13122751619625869721

MojoGrimoire.Comptime.bindingOf 5650777599171633533

MojoGrimoire.Comptime.holdOf 13670726684722643592

MojoGrimoire.Comptime.referredPlace 347062075705833427

MojoGrimoire.Comptime.closuresIn 468434338383245604

MojoGrimoire.Comptime.clauseNames 8743764450978886159

MojoGrimoire.Comptime.nameInFile 14179214286090789705
```
