import VersoManual
import MojoGrimoire.Elab.OwnedPaths
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Paths of owned slots" =>

:::moduleDocs
:::

Destroying a whole value also destroys its parts. To decide whether
one selected slot holds another, compare the paths from their roots.

:::readable MojoGrimoire.Elab.OwnedIndex.Spine MojoGrimoire.Elab.OwnedIndex.spine MojoGrimoire.Elab.OwnedIndex.spine_value (pin := MojoGrimoire.Check.splitPlace) (pin := MojoGrimoire.Check.splitPlace.indexed) (pin := MojoGrimoire.Core.movesApart) (pin := MojoGrimoire.Core.isElementField)
A variable or dereference gives a root with no fields. A transfer
preserves the path. A subscript stops the path before the element,
so the path of `x.a[0].b` ends at `a`. A tuple field belongs to the
path itself. It stops further fields unless the tuple's elements
move out separately, as when taking apart an owned tuple.
:::

:::readable MojoGrimoire.Elab.OwnedIndex.countKey MojoGrimoire.Elab.OwnedIndex.countKey_value MojoGrimoire.Elab.OwnedIndex.key MojoGrimoire.Elab.OwnedIndex.key_eq MojoGrimoire.Elab.OwnedIndex.key_below (pin := MojoGrimoire.Elab.belowPlace)
*Theorem.* Reversing the accumulated fields once and prepending the
root gives the path in order. A slot holds another as a proper part
exactly when the first path is a strict prefix of the second.
:::

:::readable MojoGrimoire.Elab.OwnedIndex.Roots MojoGrimoire.Elab.OwnedIndex.Roots.child MojoGrimoire.Elab.OwnedIndex.Roots.update MojoGrimoire.Elab.OwnedIndex.Roots.child_update
*Definition.* A tree follows the names in a path. Each branch has
a number. A missing branch gives an empty tree. Replacing one
branch leaves the others unchanged.
:::

:::readable MojoGrimoire.Elab.OwnedIndex.Roots.digits MojoGrimoire.Elab.OwnedIndex.Roots.digits_inj MojoGrimoire.Elab.OwnedIndex.Roots.code MojoGrimoire.Elab.OwnedIndex.Roots.code_inj
*Theorem.* Writing each UTF-8 byte of a name as two hexadecimal
digits distinguishes all names. Each step has at most sixteen
possible digits and an end marker.
:::

:::readable MojoGrimoire.Elab.OwnedIndex.Roots.follow MojoGrimoire.Elab.OwnedIndex.Roots.replace MojoGrimoire.Elab.OwnedIndex.Roots.follow_replace
Each name ends with a marker distinct from every digit. Thus
`x.a`, `x.ab` and `x.a.b` have separate paths. Replacing the subtree
for a whole name preserves every other name at the same level.
:::

:::readable MojoGrimoire.Elab.OwnedIndex.Roots.bucket MojoGrimoire.Elab.OwnedIndex.Roots.put MojoGrimoire.Elab.OwnedIndex.Roots.bucket_put MojoGrimoire.Elab.OwnedIndex.Roots.bucket_empty
*Theorem.* Each path has two lists of positions, both initially
empty. Adding `x.a.b` puts its position first among those at `x.a.b`
and first among those strictly below `x.a` and `x`. In general a new
position enters the first list at its own path and the second list
at each strict prefix.
:::

:::readable MojoGrimoire.Elab.OwnedIndex.Roots.parent MojoGrimoire.Elab.OwnedIndex.Roots.parent_put MojoGrimoire.Elab.OwnedIndex.Roots.parent_empty
*Theorem.* An empty tree has no enclosing slot. Adding a slot
makes it an enclosing slot exactly for paths that extend its own.
A search can stop at the first occupied path with at least one
component still to follow.
:::

```pins
MojoGrimoire.Elab.OwnedIndex.Spine 7328396260761563900

MojoGrimoire.Elab.OwnedIndex.spine 9700875678721809859

MojoGrimoire.Elab.OwnedIndex.spine_value 12068841302295964806

MojoGrimoire.Check.splitPlace 15208007830925109109

MojoGrimoire.Check.splitPlace.indexed 17080361453271531035

MojoGrimoire.Core.movesApart 5163541155338508541

MojoGrimoire.Core.isElementField 13293999092565906184

MojoGrimoire.Elab.OwnedIndex.countKey 6354254682782549125

MojoGrimoire.Elab.OwnedIndex.countKey_value 9830436667433068183

MojoGrimoire.Elab.OwnedIndex.key 804639143346634229

MojoGrimoire.Elab.OwnedIndex.key_eq 1513077116187946944

MojoGrimoire.Elab.OwnedIndex.key_below 7264201550834937522

MojoGrimoire.Elab.belowPlace 17236942304905597300

MojoGrimoire.Elab.OwnedIndex.Roots 1567087609326112718

MojoGrimoire.Elab.OwnedIndex.Roots.child 12965890367297011211

MojoGrimoire.Elab.OwnedIndex.Roots.update 11373077680462836724

MojoGrimoire.Elab.OwnedIndex.Roots.child_update 2691244472521566738

MojoGrimoire.Elab.OwnedIndex.Roots.digits 16308692079916577587

MojoGrimoire.Elab.OwnedIndex.Roots.digits_inj 7850839794208953989

MojoGrimoire.Elab.OwnedIndex.Roots.code 15154353538243159876

MojoGrimoire.Elab.OwnedIndex.Roots.code_inj 16364393343699887751

MojoGrimoire.Elab.OwnedIndex.Roots.follow 7324832650454607001

MojoGrimoire.Elab.OwnedIndex.Roots.replace 13327912437801880186

MojoGrimoire.Elab.OwnedIndex.Roots.follow_replace 13930143756437950970

MojoGrimoire.Elab.OwnedIndex.Roots.bucket 379855385704375326

MojoGrimoire.Elab.OwnedIndex.Roots.put 9943103743260889826

MojoGrimoire.Elab.OwnedIndex.Roots.bucket_put 2676241271969554506

MojoGrimoire.Elab.OwnedIndex.Roots.bucket_empty 8756067109262786156

MojoGrimoire.Elab.OwnedIndex.Roots.parent 3705722367661608795

MojoGrimoire.Elab.OwnedIndex.Roots.parent_put 4017989966346331556

MojoGrimoire.Elab.OwnedIndex.Roots.parent_empty 12086047038140878725
```
