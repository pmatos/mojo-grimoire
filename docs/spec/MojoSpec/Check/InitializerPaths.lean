import VersoManual
import MojoGrimoire.Check.InitializerPaths
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Uninitialized parts and assignments to parts" =>

:::moduleDocs
:::

The uninitialized parts of a variable are a list of paths of fields. Assigning a part removes the parts at or below it, and splits an uninitialized part above it into the other fields on the way down. This section shows that the split loses no part: every declared part apart from the assignment that was uninitialized is still covered.

:::readable MojoGrimoire.Check.DeclaredPath MojoGrimoire.Check.fieldName_of_declared MojoGrimoire.Check.fieldName_of_typedField
*Definition: declared paths.* A path of fields is declared at a type when its first field is a field of that type and the rest is declared at the type of that field. A field that a struct gives a type is one of the struct's field names.
:::

:::readable MojoGrimoire.Check.partTy_single_field MojoGrimoire.Check.partTy_step MojoGrimoire.Check.DeclaredPath.drop
The type of a part is found one field at a time, and one declared field has its declared type. What follows a prefix of a declared path is declared at the type the prefix reaches.
:::

:::readable MojoGrimoire.Check.remainder_covers MojoGrimoire.Check.initPart_preserves_cover
When a part is assigned, a declared part apart from it, neither above nor below it, that was covered by an uninitialized part stays covered. An uninitialized part that is neither at nor below the assignment, nor above it, stays as it is. One above it is split, and the other field at the depth where the two paths part covers the untouched part.
:::

:::readable MojoGrimoire.Check.initialized_noCoveredDescendant
A part that is initialized has no uninitialized part at it, above it or below it.
:::

```pins
MojoGrimoire.Check.DeclaredPath 14176465011020315806

MojoGrimoire.Check.fieldName_of_declared 16849247172853079244

MojoGrimoire.Check.fieldName_of_typedField 15173857103333316575

MojoGrimoire.Check.partTy_single_field 4617004370869716138

MojoGrimoire.Check.partTy_step 14282104327275611585

MojoGrimoire.Check.DeclaredPath.drop 11441202159204864031

MojoGrimoire.Check.remainder_covers 10599448236117532750

MojoGrimoire.Check.initPart_preserves_cover 7624158480941157190

MojoGrimoire.Check.initialized_noCoveredDescendant 11136279931793654718
```
