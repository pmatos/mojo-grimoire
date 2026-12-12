import VersoManual
import MojoGrimoire.Check.KeepFragmentStmts
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The statements of the fragments are plain" =>

:::moduleDocs
:::

The statements of three soundness fragments are plain: those of the
scalar fragment, of the first version of the fragment of list locals,
and of the fragment of
read-only struct parameters. So the facts about plain blocks apply to
each of their bodies. The statements that the shared operand grammar of
struct parameters adds to change a list, an element assignment,
`append`, `pop` and the assignment of a whole list, are not plain yet.

:::readable MojoGrimoire.Check.Untouched.scalarStmt_plain MojoGrimoire.Check.Untouched.scalarBlock_plain MojoGrimoire.Check.Untouched.listStmt_plain MojoGrimoire.Check.Untouched.listBlock_plain
The statements and blocks of the scalar fragment and of the fragment of
list locals are plain.
:::

:::readable MojoGrimoire.Check.Untouched.fieldExpr_plain MojoGrimoire.Check.Untouched.fieldArgs_plain
The expressions and arguments of the read-only struct fragment are plain because they are operands and arguments of the shared grammar.
:::

:::readable MojoGrimoire.Check.Untouched.structStmt_plain MojoGrimoire.Check.Untouched.structBlock_plain
The statements and blocks of the fragment of read-only struct parameters
are plain.
:::

```pins
MojoGrimoire.Check.Untouched.fieldExpr_plain 15056880334262355494

MojoGrimoire.Check.Untouched.fieldArgs_plain 17676139636698860079

MojoGrimoire.Check.Untouched.scalarStmt_plain 5919099706129557861

MojoGrimoire.Check.Untouched.scalarBlock_plain 2379450106584369968

MojoGrimoire.Check.Untouched.listStmt_plain 15069178317334840952

MojoGrimoire.Check.Untouched.listBlock_plain 9795707345530487049

MojoGrimoire.Check.Untouched.structStmt_plain 15949995100613242170

MojoGrimoire.Check.Untouched.structBlock_plain 16313642154880068484
```
