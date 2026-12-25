import VersoManual
import MojoGrimoire.Elab.MustWrite
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Elab.MustWrite`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "What each suffix assigns: readable blocks" =>

:::moduleDocs
:::

Each statement of a block needs the slots that the rest of its block
assigns on every path. They are found for every statement in one pass from
the end of the block.

:::readable MojoGrimoire.Elab.unionInto MojoGrimoire.Elab.unionInto_eq
*Definition: joining to a set.* Joining the slots $`A` to a set $`B` gives
$`A \cup B`; when $`A` is empty or $`B` holds none of the slots of $`A`,
$`B` is kept as it is, after $`A`.
:::

:::readable MojoGrimoire.Elab.assignsTo MojoGrimoire.Elab.assignsToBlock
*Definition: assignments to a variable.* A statement assigns a place of a
variable where the slots it assigns on every path are found: at its top,
or in a branch of an `if`, at any depth of `if`s.
:::

:::readable MojoGrimoire.Elab.mustWrite_scope MojoGrimoire.Elab.mustWriteBlock_scope MojoGrimoire.Elab.isSlot_bind MojoGrimoire.Elab.mustWriteBlock_refDecl MojoGrimoire.Elab.mustWriteBlock_reach
*Theorem: binding a reference.* Two scopes with the same assigned parts
that tell the same places from slots, but perhaps those of one variable,
find the same slots assigned on every path by a statement or a block that
assigns no place of that variable. Binding a reference changes no slot but
those of its name, and none when the name already denotes a reference. So
what the rest of a block assigns on every path is the same before and
after a `ref` binding, unless the rest assigns a place of the new
reference. Neither what a pointer to any origin may point to nor which variables hold a value changes it.
:::

:::readable MojoGrimoire.Elab.mustWriteJoin MojoGrimoire.Elab.mustWriteBlockJoin MojoGrimoire.Elab.mustWriteJoin_eq MojoGrimoire.Elab.mustWriteBlockJoin_eq
*Theorem: the slots assigned, joined.* Finding the slots that a statement
or a block assigns on every path while joining them to a set as above
finds the same slots in the same order.
:::

:::readable MojoGrimoire.Elab.mustStep MojoGrimoire.Elab.mustStep_eq
*Theorem: one pass finds what each suffix assigns.* What a block assigns
on every path follows from what the rest of it assigns in the scope after
its first statement: nothing after a `return`; for a `ref` binding or an array of
borrowed list iterators or a variable that holds pointers, the same slots, unless the name denoted no reference before and the rest
assigns a place of it, which are then found again in the scope before the
binding; for any other statement, its own slots joined to them. This is
what the block assigns on every path, so a pass from the end of a block
gives each statement what the rest of its block assigns. The rest is
walked again only at such a binding, and scanned for an assignment to the
name at each binding of a name that denoted no reference.
:::

```pins
MojoGrimoire.Elab.unionInto 15606736542185373867

MojoGrimoire.Elab.unionInto_eq 2618900368822728157

MojoGrimoire.Elab.assignsTo 17200040216651322375

MojoGrimoire.Elab.assignsToBlock 4543282431922291257

MojoGrimoire.Elab.mustWrite_scope 17985824705667525411

MojoGrimoire.Elab.mustWriteBlock_scope 3646278763944427568

MojoGrimoire.Elab.isSlot_bind 10547384779037897255

MojoGrimoire.Elab.mustWriteBlock_refDecl 5633808174736361051

MojoGrimoire.Elab.mustWriteJoin 12176776130342502621

MojoGrimoire.Elab.mustWriteBlockJoin 14077317368891286749

MojoGrimoire.Elab.mustWriteJoin_eq 5798184496905891906

MojoGrimoire.Elab.mustWriteBlockJoin_eq 17083137481319866304

MojoGrimoire.Elab.mustStep 12918928538240148442

MojoGrimoire.Elab.mustStep_eq 7270888462921513913

MojoGrimoire.Elab.mustWriteBlock_reach 1654626997274386484
```
