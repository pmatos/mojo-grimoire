import VersoManual
import MojoGrimoire.Check.EnvCases
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "What the tables give" =>

:::moduleDocs (fingerprint := "11285004507153412513")
:::

Two facts about the lookups in a program's tables.

:::readable MojoGrimoire.Check.findStruct_some MojoGrimoire.Check.fieldTy_some (fingerprint := "9959321767768951529")
A struct that a name finds is one of the program's structs, and has that name. A field has a type exactly when the first declared field of its name has that type.
:::
