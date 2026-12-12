import VersoManual
import MojoGrimoire.Soundness.CallStore
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The store a run leaves" =>

:::moduleDocs
:::

A reference names a part of a cell by a path. A call may borrow the entire cell or just a field. In either case, if the cell holds a struct, its contents remain unchanged across the call.

:::readable MojoGrimoire.Soundness.ScalarValue.unique MojoGrimoire.Soundness.Overlaps
A complete scalar has one type. *Definition: overlapping references.* Two references overlap when they are in the same cell and the path of one leads to a part of what the other reaches, so that a change through one may change what the other reaches.
:::

:::readable MojoGrimoire.Soundness.partAt MojoGrimoire.Soundness.partAt_root MojoGrimoire.Soundness.partAt_lt MojoGrimoire.Soundness.Value.get_uninit MojoGrimoire.Soundness.Value.get_append
A reference names the part that its path reaches in its cell. An empty path reaches the entire cell. If the part exists, its cell is in the store. Every path into an uninitialized value yields an uninitialized value. Following two paths in succession gives the same result as following their concatenation.
:::

:::readable MojoGrimoire.Soundness.StructRoot MojoGrimoire.Soundness.WholeValue.structShape MojoGrimoire.Soundness.StructRoot.ofRoot
*Definition: a reference into a struct cell.* A reference is in a struct cell when its cell holds a struct. A whole value of a struct type is a struct, so a reference at the root of a cell that holds one is in a struct cell.
:::

:::readable MojoGrimoire.Soundness.Overwrites MojoGrimoire.Soundness.Confined
One store overwrites another for a set of variables when it is at least as large and preserves each old cell, with one exception. A cell of one of those variables that held a scalar may hold another scalar of the same type.

A confined run never shrinks the store. It keeps every cell that holds a struct and every cell unnamed by the starting variables unchanged. Each new variable in the final environment lives in a new cell or in the cell of a starting variable.
:::

:::readable MojoGrimoire.Soundness.Overwrites.refl MojoGrimoire.Soundness.Overwrites.scalar MojoGrimoire.Soundness.Overwrites.trans MojoGrimoire.Soundness.Overwrites.mono MojoGrimoire.Soundness.Overwrites.push MojoGrimoire.Soundness.Overwrites.outside MojoGrimoire.Soundness.Overwrites.keepsStruct
Overwriting is reflexive and transitive. It preserves scalar types. An overwrite for a set of variables is also an overwrite for any larger set. Allocating a cell preserves all existing cells. An overwrite leaves cells that hold structs and cells that none of the variables names unchanged.
:::

:::readable MojoGrimoire.Soundness.Confined.refl MojoGrimoire.Soundness.Confined.ofOverwrites MojoGrimoire.Soundness.Confined.trans MojoGrimoire.Soundness.Confined.scope
A run that changes nothing is confined, and so is one that only overwrites cells of its variables. Two confined runs in a row are confined to the variables of the first, since the variables the first adds live in new cells or in cells of its starting variables. Leaving a scope forgets the variables it added.
:::

:::readable MojoGrimoire.Soundness.Confined.push MojoGrimoire.Soundness.Confined.alias MojoGrimoire.Soundness.Confined.set
Declaring a variable in a cell just past the end of the store is confined, and so is adding a variable, such as a reference, in the cell of one of the variables, or writing the cell of one of the variables when the cell holds no struct.
:::

:::readable MojoGrimoire.Soundness.Overwrites.list
A cell that holds a list still holds it once scalars of the store are overwritten.
:::

```pins
MojoGrimoire.Soundness.Overwrites.list 6317344712176965161

MojoGrimoire.Soundness.ScalarValue.unique 17891607342242313804

MojoGrimoire.Soundness.Overlaps 9395861079675383632

MojoGrimoire.Soundness.partAt 6632041882729753353

MojoGrimoire.Soundness.partAt_root 20277288534751004

MojoGrimoire.Soundness.partAt_lt 15309742421861652684

MojoGrimoire.Soundness.Value.get_uninit 8949206346600317812

MojoGrimoire.Soundness.Value.get_append 16693182503487322414

MojoGrimoire.Soundness.StructRoot 16191240394406784353

MojoGrimoire.Soundness.WholeValue.structShape 3666419005985242940

MojoGrimoire.Soundness.StructRoot.ofRoot 9483445015351835297

MojoGrimoire.Soundness.Overwrites 13284845450615431647

MojoGrimoire.Soundness.Confined 5951744145067935265

MojoGrimoire.Soundness.Overwrites.refl 6466516526654331430

MojoGrimoire.Soundness.Overwrites.scalar 16938159189275618321

MojoGrimoire.Soundness.Overwrites.trans 8531406125073960805

MojoGrimoire.Soundness.Overwrites.mono 10068625522378985071

MojoGrimoire.Soundness.Overwrites.push 7902207735960595424

MojoGrimoire.Soundness.Overwrites.outside 7543073621820000627

MojoGrimoire.Soundness.Overwrites.keepsStruct 4887855132538528350

MojoGrimoire.Soundness.Confined.refl 7768744818480807826

MojoGrimoire.Soundness.Confined.ofOverwrites 8894317170738514797

MojoGrimoire.Soundness.Confined.trans 6058512116325831031

MojoGrimoire.Soundness.Confined.scope 9020018313247319595

MojoGrimoire.Soundness.Confined.push 15706237461077327981

MojoGrimoire.Soundness.Confined.alias 15013467607307980242

MojoGrimoire.Soundness.Confined.set 1797613909763736493
```
