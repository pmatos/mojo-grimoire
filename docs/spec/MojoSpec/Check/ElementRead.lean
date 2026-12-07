import VersoManual
import MojoGrimoire.Check.ElementRead
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Reading an element of a list variable" =>

:::moduleDocs (fingerprint := "16584413510355692094")
:::

An element `xs[i]` of a list variable `xs` has the type of the list's elements. Ownership is followed for the whole list, not for a single element, so reading one element needs the list initialized. In the type and flow phases, with not every check on, validating the element's indices is validating `i` as an index of a list, and nothing more.

:::readable MojoGrimoire.Check.placeTy_found MojoGrimoire.Check.placeTy_elem_index MojoGrimoire.Check.placeTy_elem MojoGrimoire.Check.operandTy_var (fingerprint := "352831427248404115")
A variable in scope has its declared type, also as an operand. An element `p[i]` of a place has the type of the elements of the place's type, so an element of a list variable has the type of the list's elements. Finding these changes nothing.
:::

:::readable MojoGrimoire.Check.checkExprAs_place MojoGrimoire.Check.usePlace_ref MojoGrimoire.Check.usePlace_value MojoGrimoire.Check.checkArg_readPlace (fingerprint := "17259429388580820415")
Validating a place as an expression validates its indices, then its use. Used by reference, the place is read; used by value, it is read and its type must be implicitly copyable. A place passed to a `read` parameter is validated as an expression read by reference, and then its type against the parameter's.
:::

:::readable MojoGrimoire.Check.readPlace_elem (fingerprint := "4513611409394167795")
Reading an element of a list variable that is no reference bound with `ref` gives the type of the list's elements and changes nothing. Where ownership is validated, on a path that can be reached, the list is initialized.
:::

:::readable MojoGrimoire.Check.requireUnchanged_readonly (fingerprint := "16459771454433972786")
Requiring that no later change invalidates a place changes nothing.
:::

:::readable MojoGrimoire.Check.checkIndices_elem (fingerprint := "13466623681595275593")
In the type and flow phases, with not every check on, validating the indices of an element `x[i]` of a list variable is validating `i` as an index of the list, when that keeps the variable `x`, the phase and whether every check is on: neither the subscript of a list nor a constant index changes anything more.
:::

:::readable MojoGrimoire.Check.checkIndex_place MojoGrimoire.Check.checkIndex_value MojoGrimoire.Check.inIndex_ok (fingerprint := "15212767419944820157")
A place used as an index of a list is validated by reference, and any other expression that is no literal of a list and no string by value; either must then be an `Int`. An index is validated in the state of an index, with its own strictness about temporaries that a reference points into, and the strictness found before is restored after it.
:::
