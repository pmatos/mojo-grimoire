import VersoManual
import MojoGrimoire.Check.KeepFragments
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The operands of the fragments are plain" =>

:::moduleDocs (fingerprint := "15837251550818161061")
:::

The operands of the soundness fragments are plain: those of the scalar
fragment, of the fragment of list locals, of the operand grammar shared by
the fragments of struct parameters, and of the fragment of read-only
struct parameters. So are the initializers of their declarations, a list
literal included.

:::readable MojoGrimoire.Check.Untouched.scalarExpr_plain MojoGrimoire.Check.Untouched.scalarArgs_plain MojoGrimoire.Check.Untouched.placeRoot_plain MojoGrimoire.Check.Untouched.fieldRead_plain MojoGrimoire.Check.Untouched.readsField_plain (fingerprint := "3063900790583225197")
A scalar expression and scalar arguments are plain. A place of fields that
starts from a variable is plain, and so is a field read of a struct
parameter.
:::

:::readable MojoGrimoire.Check.Untouched.opExpr_plain MojoGrimoire.Check.Untouched.opArgs_plain MojoGrimoire.Check.Untouched.fieldExpr_plain MojoGrimoire.Check.Untouched.fieldArgs_plain (fingerprint := "522507169724602363")
The operands and arguments of the fragments of struct parameters are plain.
:::

:::readable MojoGrimoire.Check.Untouched.plainInit_of_all MojoGrimoire.Check.Untouched.plainInit_literal MojoGrimoire.Check.Untouched.listInit_plain MojoGrimoire.Check.Untouched.opListInit_plain (fingerprint := "16089458500779296131")
An initializer whose value is plain is plain, and so is a list literal of
plain elements, so the initializers of list variables are plain.
:::
