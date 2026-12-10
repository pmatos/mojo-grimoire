import VersoManual
import MojoGrimoire.Check.ElementRead
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Reading an element of a list variable" =>

:::moduleDocs
:::

An element `xs[i]` of a list variable `xs` has the type of the list's elements. Ownership is followed for the whole list, not for a single element, so reading one element needs the list initialized. In the type and flow phases, with not every check on, validating the element's indices is validating `i` as an index of a list, and nothing more.

:::readable MojoGrimoire.Check.placeTy_found MojoGrimoire.Check.placeTy_index_of MojoGrimoire.Check.placeTy_elem MojoGrimoire.Check.operandTy_var
A variable in scope has its declared type, also as an operand. An element `p[i]` of a place has the type of the elements of the place's type, so an element of a list variable has the type of the list's elements. Finding these changes nothing.
:::

:::readable MojoGrimoire.Check.checkArg_readPlace
For a place passed to a `read` parameter, validation reads the place by reference, checks its type against the parameter's and records where the read occurred among the argument checks.
:::

:::readable MojoGrimoire.Check.readPlace_elem
Reading an element of a list variable that is no reference bound with `ref` gives the type of the list's elements and changes nothing. Where ownership is validated, on a path that can be reached, the list is initialized.
:::

:::readable MojoGrimoire.Check.requireUnchanged_readonly MojoGrimoire.Check.bind_const_readonly
Requiring that no later change invalidates a place changes nothing. A read
that succeeds and keeps the state on every state can be dropped from a
sequence.
:::

:::readable MojoGrimoire.Check.checkIndices_elem
In the type and flow phases, with not every check on, validating the indices of an element `x[i]` of a list variable is validating `i` as an index of the list, when that keeps the variable `x`, the phase and whether every check is on: neither the subscript of a list nor a constant index changes anything more.
:::

:::readable MojoGrimoire.Check.checkIndex_place MojoGrimoire.Check.checkIndex_value MojoGrimoire.Check.inIndex_ok
A place used as an index of a list is validated by reference, and any other expression that is no literal of a list and no string by value; either must then be an `Int`. An index is validated in the state of an index, with its own strictness about temporaries that a reference points into, and the strictness found before is restored after it.
:::

:::readable MojoGrimoire.Check.operandTy_var_missing MojoGrimoire.Check.checkIndex_none MojoGrimoire.Check.checkIndices_missing MojoGrimoire.Check.elemUnknown
An unknown variable supplies no operand type, and an index of an unknown type is checked as an integer. Checking the indices of an unknown variable's element fails, since the variable is typed before its index, so a read of it is never valid.
:::

:::readable MojoGrimoire.Check.checkArg_ownedPlace
Passing a place to a `var` argument reads its value and checks its type against the parameter's type.
:::

```pins
MojoGrimoire.Check.placeTy_found 3858912775998453187

MojoGrimoire.Check.placeTy_index_of 1294790770593326339

MojoGrimoire.Check.placeTy_elem 11559400261433035044

MojoGrimoire.Check.operandTy_var 12774707762377691292

MojoGrimoire.Check.checkArg_readPlace 17799723243234534027

MojoGrimoire.Check.readPlace_elem 4513611409394167795

MojoGrimoire.Check.requireUnchanged_readonly 16459771454433972786

MojoGrimoire.Check.bind_const_readonly 14790382245021083185

MojoGrimoire.Check.checkIndices_elem 13466623681595275593

MojoGrimoire.Check.checkIndex_place 10985496394875810443

MojoGrimoire.Check.checkIndex_value 14185650923577281074

MojoGrimoire.Check.inIndex_ok 15905834720437160733

MojoGrimoire.Check.operandTy_var_missing 1662905549925452463

MojoGrimoire.Check.checkIndex_none 14408604107516077578

MojoGrimoire.Check.checkIndices_missing 4129111897468508529

MojoGrimoire.Check.elemUnknown 6419465013030686275

MojoGrimoire.Check.checkArg_ownedPlace 2879887727827108070
```
