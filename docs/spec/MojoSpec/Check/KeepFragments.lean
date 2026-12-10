import VersoManual
import MojoGrimoire.Check.KeepFragments
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The operands of the fragments are plain" =>

:::moduleDocs (fingerprint := "5519710312578789595")
:::

The operands of the soundness fragments are plain: those of the scalar
fragment, of the fragment of list locals, of the operand grammar shared
by the fragments of struct parameters, and so of the fragment of
read-only struct parameters. So are the initializers of
their declarations, a list literal included.

:::readable MojoGrimoire.Check.Untouched.scalarExpr_plain MojoGrimoire.Check.Untouched.scalarArgs_plain MojoGrimoire.Check.Untouched.placeRoot_plain MojoGrimoire.Check.Untouched.fieldRead_plain (fingerprint := "1439813387334930147")
A scalar expression and scalar arguments are plain, and so is a place of
fields that starts from a variable.
:::

:::readable MojoGrimoire.Check.Untouched.opExpr_plain MojoGrimoire.Check.Untouched.opArgs_plain MojoGrimoire.Check.Untouched.fieldExpr_plain MojoGrimoire.Check.Untouched.fieldArgs_plain (fingerprint := "522507169724602363")
The operands and arguments of the operand grammar of struct parameters
are plain, and so are those of the fragment of read-only struct
parameters, which that grammar includes.
:::

:::readable MojoGrimoire.Check.Untouched.plainInit_of_all MojoGrimoire.Check.Untouched.plainInit_literal MojoGrimoire.Check.Untouched.listInit_plain (fingerprint := "4797698958645249323")
An initializer whose value is plain is plain, and so is a list literal of
plain elements, so the initializers of list variables are plain.
:::
