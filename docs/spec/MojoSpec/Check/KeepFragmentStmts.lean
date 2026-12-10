import VersoManual
import MojoGrimoire.Check.KeepFragmentStmts
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The statements of the fragments are plain" =>

:::moduleDocs (fingerprint := "5152395208214045109")
:::

The statements of the pinned soundness fragments are plain: those of the
scalar fragment, of the fragment of list locals, and of the fragment of
read-only struct parameters. So the facts about plain blocks apply to
each of their bodies. The statements that the shared operand grammar of
struct parameters adds to change a list, an element assignment,
`append`, `pop` and the assignment of a whole list, are not plain yet.

:::readable MojoGrimoire.Check.Untouched.scalarStmt_plain MojoGrimoire.Check.Untouched.scalarBlock_plain MojoGrimoire.Check.Untouched.listStmt_plain MojoGrimoire.Check.Untouched.listBlock_plain (fingerprint := "12105407766512414407")
The statements and blocks of the scalar fragment and of the fragment of
list locals are plain.
:::

:::readable MojoGrimoire.Check.Untouched.structStmt_plain MojoGrimoire.Check.Untouched.structBlock_plain (fingerprint := "1511705828927633533")
The statements and blocks of the fragment of read-only struct parameters
are plain.
:::
