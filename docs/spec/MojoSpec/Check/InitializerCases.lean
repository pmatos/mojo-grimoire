import VersoManual
import MojoGrimoire.Check.InitializerCases
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The fields of an accepted struct" =>

:::moduleDocs (fingerprint := "4183916337288122729")
:::

The receiver of an initializer starts blank, laid out field by field. This section gives what an accepted program says of the declared fields that make that layout possible.

:::readable MojoGrimoire.Check.checkFieldType MojoGrimoire.Check.validFieldType_of_check (fingerprint := "5937224272151012558")
*Definition: the test of a field's type.* Each declared field of a struct must have a valid type, so every field of a struct whose declarations pass has one.
:::

:::readable MojoGrimoire.Check.declaredFieldStruct_of_check MojoGrimoire.Check.acceptedFieldsDistinct (fingerprint := "10674489036458711768")
In an accepted program, a field of a struct type names a struct of the program, and the fields of each struct have distinct names.
:::
