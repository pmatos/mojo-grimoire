import VersoManual
import MojoGrimoire.Check.TypeNameFacts
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders
`MojoGrimoire.Check.TypeNameFacts`.
-/

#doc (Manual) "Type names: readable blocks" =>

:::moduleDocs (fingerprint := "17615460501053828986")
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
