import VersoManual
import MojoGrimoire.Check.ElementRead
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Reading an element of a list variable" =>

:::moduleDocs (fingerprint := "3016479117149184008")
:::

An element `xs[i]` of a list variable `xs` has the type of the list's elements. Ownership is followed for the whole list, not for a single element, so reading one element needs the list initialized. In the type and flow phases, with not every check on, validating the element's indices is validating `i` as an index of a list, and nothing more.

:::readable MojoGrimoire.Check.placeTy_found MojoGrimoire.Check.placeTy_index_of MojoGrimoire.Check.placeTy_elem MojoGrimoire.Check.operandTy_var (fingerprint := "352831427248404115")
A variable in scope has its declared type, also as an operand. An element `p[i]` of a place has the type of the elements of the place's type, so an element of a list variable has the type of the list's elements. Finding these changes nothing.
:::

:::readable MojoGrimoire.Check.checkArg_readPlace (fingerprint := "17799723243234534027")
For a place passed to a `read` parameter, validation reads the place by reference, checks its type against the parameter's and records where the read occurred among the argument checks.
:::

:::readable MojoGrimoire.Check.readPlace_elem (fingerprint := "4513611409394167795")
Reading an element of a list variable that is no reference bound with `ref` gives the type of the list's elements and changes nothing. Where ownership is validated, on a path that can be reached, the list is initialized.
:::

:::readable MojoGrimoire.Check.requireUnchanged_readonly MojoGrimoire.Check.bind_const_readonly (fingerprint := "16974213813805384440")
Requiring that no later change invalidates a place changes nothing. A read
that succeeds and keeps the state on every state can be dropped from a
sequence.
:::

:::readable MojoGrimoire.Check.checkIndices_elem (fingerprint := "13466623681595275593")
In the type and flow phases, with not every check on, validating the indices of an element `x[i]` of a list variable is validating `i` as an index of the list, when that keeps the variable `x`, the phase and whether every check is on: neither the subscript of a list nor a constant index changes anything more.
:::

:::readable MojoGrimoire.Check.checkIndex_place MojoGrimoire.Check.checkIndex_value MojoGrimoire.Check.inIndex_ok (fingerprint := "15212767419944820157")
A place used as an index of a list is validated by reference, and any other expression that is no literal of a list and no string by value; either must then be an `Int`. An index is validated in the state of an index, with its own strictness about temporaries that a reference points into, and the strictness found before is restored after it.
:::

:::readable MojoGrimoire.Check.operandTy_var_missing MojoGrimoire.Check.checkIndex_none MojoGrimoire.Check.elemUnknown MojoGrimoire.Check.expect_noChange (fingerprint := "8259851689890700662")
An unknown variable supplies no operand type. Its index can still be checked as an integer, but a successful index check that adds no variable to scope cannot make the read valid. Checking that a type is the expected type preserves the state.
:::

:::readable MojoGrimoire.Check.checkArg_ownedPlace (fingerprint := "2879887727827108070")
Passing a place to a `var` argument reads its value and checks its type against the parameter's type.
:::
