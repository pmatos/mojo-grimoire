import VersoManual
import MojoGrimoire.Soundness.StructEffect
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Field writes as seen by the caller" =>

:::moduleDocs
:::

Suppose a caller lends `p.left` as `q`. A write to `q.a` changes the part named by `p.left.a`. A later read of that part sees the new value. The write preserves the types of both `q` and `p` if both were whole, and is also possible when another part of `p` is blank.

:::readable MojoGrimoire.Soundness.WholeValue.retype
Two whole values of one type have the same shape. Any typing of the first as a whole value also holds for the second, even under another set of struct declarations.
:::

:::readable MojoGrimoire.Soundness.WholeFields.declared MojoGrimoire.Soundness.WholeValue.reached
Each field found in a whole struct has a declaration. Every path that reaches a part of a whole value consists of declared field steps and leads to a whole value of the resulting type.
:::

:::readable MojoGrimoire.Soundness.WholeValue.afterSet
Replacing a whole value with another of its type preserves the type of every whole part. Inside the replacement, the same fields exist at the same types. In a valid program, a whole struct containing the replacement still has all its declared fields at their types. Disjoint parts retain their values.
:::

:::readable MojoGrimoire.Soundness.WholeValue.overwritePart MojoGrimoire.Soundness.FieldWrite.overwrites
A write through a named borrow into a struct cell satisfies the caller's overwrite rule when the full destination path is permitted. The borrowed part must be whole. The write can replace a scalar or an entire nested struct.
:::

```pins
MojoGrimoire.Soundness.WholeValue.retype 15370341887961449996

MojoGrimoire.Soundness.WholeFields.declared 4434842535007854518

MojoGrimoire.Soundness.WholeValue.reached 7534598301189137261

MojoGrimoire.Soundness.WholeValue.afterSet 14295178064745630145

MojoGrimoire.Soundness.FieldWrite.overwrites 17978890902747137923

MojoGrimoire.Soundness.WholeValue.overwritePart 18071057992810832016
```
