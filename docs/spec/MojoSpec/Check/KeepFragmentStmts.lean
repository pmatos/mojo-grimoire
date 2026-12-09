import VersoManual
import MojoGrimoire.Check.KeepFragmentStmts
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The statements of the fragments are plain" =>

:::moduleDocs (fingerprint := "6643951228824818214")
:::

The statements of the soundness fragments are plain: those of the scalar
fragment, of the fragment of list locals, of the fragment that the
operand grammar of struct parameters gives, and of the fragment of
read-only struct parameters. So the facts about plain blocks apply to
each of their bodies.

:::readable MojoGrimoire.Check.Untouched.scalarStmt_plain MojoGrimoire.Check.Untouched.scalarBlock_plain MojoGrimoire.Check.Untouched.listStmt_plain MojoGrimoire.Check.Untouched.listBlock_plain (fingerprint := "12105407766512414407")
The statements and blocks of the scalar fragment and of the fragment of
list locals are plain.
:::

:::readable MojoGrimoire.Check.Untouched.opStmt_plain MojoGrimoire.Check.Untouched.opBlock_plain MojoGrimoire.Check.Untouched.structStmt_plain MojoGrimoire.Check.Untouched.structBlock_plain (fingerprint := "16419252587342720994")
The statements and blocks of the fragments of struct parameters are plain.
:::
