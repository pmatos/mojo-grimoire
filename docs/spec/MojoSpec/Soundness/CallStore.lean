import VersoManual
import MojoGrimoire.Soundness.CallStore
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The store a run leaves" =>

:::moduleDocs
:::

A reference names a part of a cell by a path. A call may borrow the entire cell or just a field. Permitting a write to one field leaves every disjoint field unchanged, including fields reached through other borrows of the same cell.

:::readable MojoGrimoire.Soundness.ScalarValue.unique MojoGrimoire.Soundness.Overlaps
A complete scalar has one type. *Definition: overlapping references.* Two references overlap when they are in the same cell and the path of one leads to a part of what the other reaches, so that a change through one may change what the other reaches.
:::

:::readable MojoGrimoire.Soundness.partAt MojoGrimoire.Soundness.partAt_root MojoGrimoire.Soundness.partAt_lt MojoGrimoire.Soundness.Value.get_uninit MojoGrimoire.Soundness.Value.get_append
A reference names the part that its path reaches in its cell. An empty path reaches the entire cell. If the part exists, its cell is in the store. Every path into an uninitialized value yields an uninitialized value. Following two paths in succession gives the same result as following their concatenation.
:::

:::readable MojoGrimoire.Soundness.StructRoot MojoGrimoire.Soundness.WholeValue.structShape MojoGrimoire.Soundness.StructRoot.ofRoot
*Definition: a reference into a struct cell.* A reference is in a struct cell when its cell holds a struct. A whole value of a struct type is a struct, so a reference at the root of a cell that holds one is in a struct cell.
:::

:::readable MojoGrimoire.Soundness.StructChange MojoGrimoire.Soundness.StructChange.same MojoGrimoire.Soundness.StructChange.unchanged MojoGrimoire.Soundness.StructChange.trans
A struct cell retains its struct name. At every path disjoint from all permitted writes, the part reached stays exactly the same. Every scalar part keeps its type. In a valid program every whole struct part also keeps its type, even if it contains the write. These conditions hold when nothing changes and compose across successive writes. If the permitted paths are all in other cells, the entire cell stays unchanged.
:::

:::readable MojoGrimoire.Soundness.OverwritesAt MojoGrimoire.Soundness.Overwrites MojoGrimoire.Soundness.Overwrites.cells
One store overwrites another for a set of variables and permitted paths when it is at least as large and preserves each old cell except for two kinds of change. A variable's scalar cell may hold another scalar of the same type. A variable's struct cell may change at permitted paths as above. With no permitted paths, only the scalar changes remain.
:::

:::readable MojoGrimoire.Soundness.OverwritesAt.structChange MojoGrimoire.Soundness.OverwritesAt.root MojoGrimoire.Soundness.OverwritesAt.whole MojoGrimoire.Soundness.OverwritesAt.scalar MojoGrimoire.Soundness.OverwritesAt.list
Every reference starting in a struct cell still starts in a struct cell. In a valid program, a whole part stays whole at its type even if another part of that cell was blank. When no field writes are permitted, or when the part holds a scalar, the same conclusion needs no validity assumption. Scalar cells keep their types and list cells retain their exact contents.
:::

:::readable MojoGrimoire.Soundness.OverwritesAt.refl MojoGrimoire.Soundness.Overwrites.refl MojoGrimoire.Soundness.OverwritesAt.trans MojoGrimoire.Soundness.OverwritesAt.mono MojoGrimoire.Soundness.OverwritesAt.within MojoGrimoire.Soundness.Overwrites.push MojoGrimoire.Soundness.OverwritesAt.outside
A store overwrites itself under any permissions. Overwrites compose under the same permissions. They also hold for a larger set of variables or when each permitted path is covered by a path to the same part or one containing it. Allocating a cell preserves all existing cells. An overwrite leaves cells that none of the variables names unchanged.
:::

:::readable MojoGrimoire.Soundness.OverwritesAt.back MojoGrimoire.Soundness.OverwritesAt.past
If an original cell holds a scalar after an overwrite, it held one of the same type before the overwrite. Further changes confined to cells beyond the original store preserve the overwrite relation when they leave the size unchanged.
:::

:::readable MojoGrimoire.Soundness.ConfinedTo MojoGrimoire.Soundness.Confined
A confined run never shrinks the store. It keeps every cell unnamed by the starting variables unchanged and respects the permitted paths in struct cells. Each new variable in the final environment lives in a new cell or in the cell of a starting variable. With no permitted paths, every struct cell stays unchanged.
:::

:::readable MojoGrimoire.Soundness.Confined.refl MojoGrimoire.Soundness.Confined.ofOverwrites MojoGrimoire.Soundness.ConfinedTo.trans MojoGrimoire.Soundness.ConfinedTo.scope
A run that changes nothing is confined, and so is one that only overwrites cells of its variables. Two confined runs in a row are confined to the variables of the first, since the variables the first adds live in new cells or in cells of its starting variables. Leaving a scope forgets the variables it added.
:::

:::readable MojoGrimoire.Soundness.Confined.push MojoGrimoire.Soundness.Confined.alias MojoGrimoire.Soundness.Confined.set
Declaring a variable in a cell just past the end of the store is confined, and so is adding a variable, such as a reference, in the cell of one of the variables, or writing the cell of one of the variables when the cell holds no struct.
:::

```pins
MojoGrimoire.Soundness.OverwritesAt.back 6215110313224170662

MojoGrimoire.Soundness.OverwritesAt.past 4791873921934671657

MojoGrimoire.Soundness.OverwritesAt.list 8828515333779401082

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

MojoGrimoire.Soundness.Overwrites 7030808580236977810

MojoGrimoire.Soundness.Confined 18077227126905850580

MojoGrimoire.Soundness.Overwrites.refl 6466516526654331430

MojoGrimoire.Soundness.OverwritesAt.scalar 5784847119515813245

MojoGrimoire.Soundness.OverwritesAt.trans 13134270659248311530

MojoGrimoire.Soundness.OverwritesAt.mono 11501117243824919220

MojoGrimoire.Soundness.Overwrites.push 7902207735960595424

MojoGrimoire.Soundness.OverwritesAt.outside 13469247298361150583

MojoGrimoire.Soundness.Confined.refl 7768744818480807826

MojoGrimoire.Soundness.Confined.ofOverwrites 16982448935623305871

MojoGrimoire.Soundness.ConfinedTo.trans 12151900174337852879

MojoGrimoire.Soundness.ConfinedTo.scope 17320890986513017307

MojoGrimoire.Soundness.Confined.push 15706237461077327981

MojoGrimoire.Soundness.Confined.alias 15013467607307980242

MojoGrimoire.Soundness.Confined.set 1797613909763736493

MojoGrimoire.Soundness.StructChange 5097977813904953907

MojoGrimoire.Soundness.StructChange.same 14203536467680865449

MojoGrimoire.Soundness.StructChange.unchanged 12356623481032877781

MojoGrimoire.Soundness.StructChange.trans 4552904603862160095

MojoGrimoire.Soundness.OverwritesAt 8704389062946917866

MojoGrimoire.Soundness.Overwrites.cells 16219655012226932838

MojoGrimoire.Soundness.OverwritesAt.structChange 9460272017351928203

MojoGrimoire.Soundness.OverwritesAt.root 3185302909511109526

MojoGrimoire.Soundness.OverwritesAt.whole 10502007968995638711

MojoGrimoire.Soundness.OverwritesAt.within 5898225818888815477

MojoGrimoire.Soundness.ConfinedTo 9718554570629003069

MojoGrimoire.Soundness.OverwritesAt.refl 10737382518824478085
```
