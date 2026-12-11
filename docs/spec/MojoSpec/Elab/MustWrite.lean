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

:::readable MojoGrimoire.Elab.filter_keep MojoGrimoire.Elab.unionInto MojoGrimoire.Elab.unionInto_eq
*Definition: joining to a set.* A filter that keeps every slot keeps the
list. Joining the slots $`A` to a set $`B` gives
$`A \cup B`; when $`A` is empty or $`B` holds none of the slots of $`A`,
$`B` is kept as it is, after $`A`.
:::

:::readable MojoGrimoire.Elab.assignsTo MojoGrimoire.Elab.assignsToBlock
*Definition: assignments to a variable.* A statement assigns a place of a
variable where the slots it assigns on every path are found: at its top,
or in a branch of an `if`, at any depth of `if`s.
:::

:::readable MojoGrimoire.Elab.mustWrite_scope MojoGrimoire.Elab.mustWriteBlock_scope MojoGrimoire.Elab.isSlot_bind MojoGrimoire.Elab.mustWriteBlock_refDecl
*Theorem: binding a reference.* Two scopes with the same assigned parts
that tell the same places from slots, but perhaps those of one variable,
find the same slots assigned on every path by a statement or a block that
assigns no place of that variable. Binding a reference changes no slot but
those of its name, and none when the name already denotes a reference. So
what the rest of a block assigns on every path is the same before and
after a `ref` binding, unless the rest assigns a place of the new
reference.
:::

:::readable MojoGrimoire.Elab.mustStep MojoGrimoire.Elab.mustStep_eq
*Theorem: one pass finds what each suffix assigns.* What a block assigns
on every path follows from what the rest of it assigns in the scope after
its first statement: nothing after a `return`; for a `ref` binding, the
same slots, unless the rest assigns a place of the new reference, which is
then found again in the scope before it; for any other statement, its own
slots joined to them. This is what the block assigns on every path, so a
pass from the end of a block gives each statement what the rest of its
block assigns, walking the rest again only at such a binding.
:::

```pins
MojoGrimoire.Elab.filter_keep 4930100319016041302

MojoGrimoire.Elab.unionInto 9496739655176437119

MojoGrimoire.Elab.unionInto_eq 2618900368822728157

MojoGrimoire.Elab.assignsTo 11457339810399890908

MojoGrimoire.Elab.assignsToBlock 10245392356756884458

MojoGrimoire.Elab.mustWrite_scope 17985824705667525411

MojoGrimoire.Elab.mustWriteBlock_scope 3646278763944427568

MojoGrimoire.Elab.isSlot_bind 7959691514640052098

MojoGrimoire.Elab.mustWriteBlock_refDecl 11842735985781362537

MojoGrimoire.Elab.mustStep 13303305611712461077

MojoGrimoire.Elab.mustStep_eq 7270888462921513913
```
