import VersoManual
import MojoGrimoire.Check.ElementRead
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Reading an element of a list variable" =>

:::moduleDocs (fingerprint := "6144552489157292391")
:::

An element `xs[i]` of a list variable `xs` has the type of the list's elements. Ownership is followed for the whole list, not for a single element, so reading one element needs the list initialized. Outside instantiation, validating the element's indices is validating `i` as an index of a list, and nothing more.

:::readable MojoGrimoire.Check.lookup_run MojoGrimoire.Check.placeTy_found MojoGrimoire.Check.operandTy_var MojoGrimoire.Check.placeTy_elem (fingerprint := "2024620871116312277")
A name that a variable in scope has stands for the innermost such variable, whose declared type is the type of the variable, also as an operand. An element of a list variable has the type of the list's elements. Finding these changes nothing.
:::

:::readable MojoGrimoire.Check.checkExprAs_place MojoGrimoire.Check.checkArg_readPlace (fingerprint := "18196349422042992056")
Validating a place as an expression validates its indices, then its use: a read, or an implicit copy. A place passed to a `read` parameter is validated as an expression read by reference, and then its type against the parameter's.
:::

:::readable MojoGrimoire.Check.readPlace_elem (fingerprint := "4513611409394167795")
Reading an element of a list variable that is no reference bound with `ref` gives the type of the list's elements and changes nothing. Where ownership is validated, on a path that can be reached, the list is initialized.
:::

:::readable MojoGrimoire.Check.requireUnchanged_readonly (fingerprint := "16459771454433972786")
Requiring that no later change invalidates a place changes nothing.
:::

:::readable MojoGrimoire.Check.checkIndices_elem (fingerprint := "795574973031149747")
Outside instantiation, validating the indices of an element `x[i]` of a list variable is validating `i` as an index of the list, when that keeps the variables and the phase: neither the subscript of a list nor a constant index changes anything more.
:::

:::readable MojoGrimoire.Check.checkIndex_place MojoGrimoire.Check.checkIndex_value MojoGrimoire.Check.inIndex_ok (fingerprint := "6764710403311108563")
A place used as an index of a list is validated by reference, and any other expression that is no literal of a list and no string by value; either must then be an `Int`. An index is validated with its own strictness about temporaries that a reference points into, and the strictness found before is restored after it.
:::
