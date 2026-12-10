import VersoManual
import MojoGrimoire.Check.PartsLinkedAssign
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Check.PartsLinkedAssign`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Assigning keeps the marks linked: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.mem_assignedPieces MojoGrimoire.Check.mem_assignedPieces_of_uninit
The pieces after assigning a part are the earlier pieces not at or below it, and the parts that it builds from each uninitialized part strictly above it down to the part above the assigned one.
:::

:::readable MojoGrimoire.Check.assigned_covered MojoGrimoire.Check.assigned_piece MojoGrimoire.Check.assigned_above
After the assignment the uninitialized parts and those that may hold a value still cover the variable. A piece stays a piece, except the root of a receiver built whole, which the parts that may hold a value then hold all of. A part strictly above the assigned part is a piece, has a part below it moved out, or is held whole by the parts that may hold a value.
:::

:::readable MojoGrimoire.Check.PartsLinked.assigned MojoGrimoire.Check.PartsLinked.assignedRecord MojoGrimoire.Check.PartsLinked.outSelfAssigned
Assigning a valid part of a variable keeps the marks of its record linked, whatever it marks touched, when every struct names each of its fields once. The record that an assignment leaves builds the whole receiver of an initializer only when nothing stays uninitialized, so it keeps them linked. The receiver of a method other than an initializer that is declared as an output starts unbuilt, without linked marks; assigning it whole links them.
:::

```pins
MojoGrimoire.Check.mem_assignedPieces 17126056605010888166

MojoGrimoire.Check.mem_assignedPieces_of_uninit 15206406680570361823

MojoGrimoire.Check.assigned_covered 3805149983195761414

MojoGrimoire.Check.assigned_piece 13449693704102089968

MojoGrimoire.Check.assigned_above 12897780730877133751

MojoGrimoire.Check.PartsLinked.assigned 11108896065178245012

MojoGrimoire.Check.PartsLinked.assignedRecord 15662667659369497425

MojoGrimoire.Check.PartsLinked.outSelfAssigned 15111524062603420875
```
