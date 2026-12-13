import VersoManual
import MojoGrimoire.Soundness.StructWrite
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Writing through a borrowed struct" =>

:::moduleDocs
:::

Suppose a function receives `p.left` as a mutable parameter `q` and assigns to `q.a`. The destination is `p.left.a`. The assignment keeps both `q.b` and `p.right` as they were just before the write.

:::readable MojoGrimoire.Soundness.Value.set_append
A write can be split where a borrow starts. Following the full path and replacing the part there has the same effect as changing the borrowed value at the remaining path and putting it back.
:::

:::readable MojoGrimoire.Soundness.WholeValue.setField
In a valid program, replacing a declared field of a whole struct with a whole value of the field's type leaves the struct whole. The empty path replaces the struct itself.
:::

:::readable MojoGrimoire.Soundness.FieldWrite MojoGrimoire.Soundness.WholeValue.writeField
The cell must hold a struct and the borrowed part must be whole. The rest of the cell may contain blank fields. Writing a whole value of the declared type succeeds at every stack depth, leaves a struct in the cell and keeps the borrowed part whole. It preserves the output and the stack depth. The destination now holds the new value. Every disjoint part keeps its previous contents, even if it is blank.
:::

:::readable MojoGrimoire.Soundness.FieldWrite.enclosing
When the caller's enclosing struct was also whole, it stays whole. The path from the enclosing struct to the borrowed field followed by the path from the borrow to the destination describes the same write in the same store.
:::

:::readable MojoGrimoire.Soundness.assignWholePart
For a direct binding, assigning either the variable or a field first evaluates the expression. If the destination then holds a whole value and the write succeeds, the assignment keeps the same bindings and leaves the effects of the write. This rule assumes there are no destructors.
:::

:::readable MojoGrimoire.Soundness.assignStructField
For assignment through a struct parameter in a program without destructors, suppose evaluating the right-hand side gives a whole value of the declared type and leaves the borrow whole in a struct cell. The assignment writes the narrowed result into that store. Destroying the old field changes no further cell. The effects of evaluating the expression are accounted for separately from the write.
:::

```pins
MojoGrimoire.Soundness.Value.set_append 11569918103171159699

MojoGrimoire.Soundness.WholeValue.setField 10788779694743525209

MojoGrimoire.Soundness.FieldWrite 15599525398902097378

MojoGrimoire.Soundness.WholeValue.writeField 7324563062922694023

MojoGrimoire.Soundness.FieldWrite.enclosing 1659630579777050041

MojoGrimoire.Soundness.assignStructField 13045565182315984742

MojoGrimoire.Soundness.assignWholePart 6965886862545858620
```
