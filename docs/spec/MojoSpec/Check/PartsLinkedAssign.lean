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

:::moduleDocs (fingerprint := "4325738639813498397")
:::

:::readable MojoGrimoire.Check.mem_assignedPieces MojoGrimoire.Check.mem_assignedPieces_of_uninit (fingerprint := "7390016772130715498")
The pieces after assigning a part are the earlier pieces not at or below it, and the parts that it builds from each uninitialized part strictly above it down to the part above the assigned one.
:::

:::readable MojoGrimoire.Check.assigned_covered MojoGrimoire.Check.assigned_piece MojoGrimoire.Check.assigned_above (fingerprint := "8418215478226319373")
After the assignment the uninitialized parts and those that may hold a value still cover the variable. A piece stays a piece, except the root of a receiver built whole, which the parts that may hold a value then hold all of. A part strictly above the assigned part is a piece, has a part below it moved out, or is held whole by the parts that may hold a value.
:::

:::readable MojoGrimoire.Check.PartsLinked.assigned MojoGrimoire.Check.PartsLinked.assignedRecord MojoGrimoire.Check.PartsLinked.outSelfAssigned (fingerprint := "17839871874258946566")
Assigning a valid part of a variable keeps the marks of its record linked, whatever it marks touched, when every struct names each of its fields once. The record that an assignment leaves builds the whole receiver of an initializer only when nothing stays uninitialized, so it keeps them linked. The receiver of a method other than an initializer that is declared as an output starts unbuilt, without linked marks; assigning it whole links them.
:::
