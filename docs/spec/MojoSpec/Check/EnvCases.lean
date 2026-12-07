import VersoManual
import MojoGrimoire.Check.EnvCases
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "What the tables give" =>

:::moduleDocs (fingerprint := "15724351339049582500")
:::

Two facts about the lookups in a program's tables, and the facts about type
names they give.

:::readable MojoGrimoire.Check.findStruct_some MojoGrimoire.Check.fieldTy_some (fingerprint := "9959321767768951529")
A struct that a name finds is one of the program's structs, and has that name. A field has a type exactly when the first declared field of its name has that type.
:::

:::readable MojoGrimoire.Check.unknownTyName_eq_none_of_declarable (fingerprint := "11935331692123105242")
*Fact: a declared type names its declarations.* A type that a variable may
have names no struct that the program does not declare: no name in it is
left without a declaration.
:::

:::readable MojoGrimoire.Check.unknownTyName_names MojoGrimoire.Check.typeNameError_names MojoGrimoire.Check.typeError_names (fingerprint := "9503049674606349435")
*Fact: two programs that declare the same struct names name the same
declarations.* A type that names no declaration in one names none in the
other, and the error of a name in a type, and of a type that no value may
have, is the same in both.
:::
