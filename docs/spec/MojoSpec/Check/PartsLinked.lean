import VersoManual
import MojoGrimoire.Check.PartsLinked
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Check.PartsLinked`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Linked marks of a record: readable blocks" =>

:::moduleDocs (fingerprint := "12434073162161468172")
:::

:::readable MojoGrimoire.Check.PartsLinked (fingerprint := "15094246831044771977")
The marks of the record of a variable are linked. Its uninitialized parts are apart, and so are its parts that may hold a value; together they cover the whole variable, and each part that may hold a value is a valid path. A part strictly above an uninitialized part was split: it is a piece, built from its fields, or a part between them was moved out. A part strictly above a part that may hold a value is a piece, has a part at or below it, deeper than the depth that counts, moved out, or the parts that may hold a value hold all of it. Only parts from a given depth down count: the first level for the receiver of a destructor, the whole variable otherwise.
:::

:::readable MojoGrimoire.Check.PartsLinked.whole MojoGrimoire.Check.PartsLinked.blank MojoGrimoire.Check.PartsLinked.declared MojoGrimoire.Check.PartsLinked.refilled MojoGrimoire.Check.paramState_linked (fingerprint := "8893492067163196963")
A variable declared with a value, a variable declared without one, and each parameter, start with linked marks. So does a hidden variable once a value is stored in it: it then holds all of that value, with nothing moved, touched or built.
:::

:::readable MojoGrimoire.Check.PartsLinked.join MojoGrimoire.Check.PartsLinked.joinMay (fingerprint := "17683080459293084110")
Joining the records of two branches keeps the marks linked, both the join after a conditional and the join at the head of a loop, which keeps the uninitialized parts of the record before the loop.
:::
