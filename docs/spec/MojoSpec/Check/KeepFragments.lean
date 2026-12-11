import VersoManual
import MojoGrimoire.Check.KeepFragments
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The operands of the fragments are plain" =>

:::moduleDocs
:::

The operands of the soundness fragments are plain: those of the scalar
fragment, of the first version of the fragment of list locals, of the
operand grammar shared
by the fragments of struct parameters, and so of the fragment of
read-only struct parameters. So are the initializers of
their declarations, a list literal included.

:::readable MojoGrimoire.Check.Untouched.scalarExpr_plain MojoGrimoire.Check.Untouched.scalarArgs_plain MojoGrimoire.Check.Untouched.placeRoot_plain MojoGrimoire.Check.Untouched.fieldRead_plain
A scalar expression and scalar arguments are plain, and so is a place of
fields that starts from a variable.
:::

:::readable MojoGrimoire.Check.Untouched.opExpr_plain MojoGrimoire.Check.Untouched.opArgs_plain MojoGrimoire.Check.Untouched.fieldExpr_plain MojoGrimoire.Check.Untouched.fieldArgs_plain
The operands and arguments of the operand grammar of struct parameters
are plain, and so are those of the fragment of read-only struct
parameters, which that grammar includes. A forwarded argument
is plain because it follows only fields from its variable.
:::

:::readable MojoGrimoire.Check.Untouched.plainInit_of_all MojoGrimoire.Check.Untouched.plainInit_literal MojoGrimoire.Check.Untouched.listInit_plain
An initializer whose value is plain is plain, and so is a list literal of
plain elements, so the initializers of list variables are plain.
:::

```pins
MojoGrimoire.Check.Untouched.scalarExpr_plain 1332789051285440685

MojoGrimoire.Check.Untouched.scalarArgs_plain 13786827732347318085

MojoGrimoire.Check.Untouched.placeRoot_plain 11383413061901945579

MojoGrimoire.Check.Untouched.fieldRead_plain 1108385426632291207

MojoGrimoire.Check.Untouched.opExpr_plain 14481143100905594353

MojoGrimoire.Check.Untouched.opArgs_plain 5558214224405016545

MojoGrimoire.Check.Untouched.fieldExpr_plain 15056880334262355494

MojoGrimoire.Check.Untouched.fieldArgs_plain 17676139636698860079

MojoGrimoire.Check.Untouched.plainInit_of_all 965656796817256350

MojoGrimoire.Check.Untouched.plainInit_literal 8090770881961737906

MojoGrimoire.Check.Untouched.listInit_plain 4049924809476040483
```
