import VersoManual
import MojoGrimoire.Check.ElaborationWrapsSource
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Releases in the explicit form of a source expression" =>

:::moduleDocs (fingerprint := "4060155357278830779")
:::

:::readable MojoGrimoire.Check.TypeCleanup.source_dropFree MojoGrimoire.Check.TypeCleanup.sourceList_dropFree MojoGrimoire.Check.TypeCleanup.sourcePlace_dropFree MojoGrimoire.Check.TypeCleanup.wrapTemp_dropFree MojoGrimoire.Check.TypeCleanup.wrapLateGetters_dropFree MojoGrimoire.Check.TypeCleanup.tempExpr_dropFree MojoGrimoire.Check.TypeCleanup.tempPlace_dropFree MojoGrimoire.Check.TypeCleanup.tempArgs_dropFree MojoGrimoire.Check.TypeCleanup.elaborated_wraps (fingerprint := "9546738366989782371")
A source expression, operand list or place is free of releases, and naming temporaries adds none. So for a source expression, the second pass wraps what the first gives.
:::
