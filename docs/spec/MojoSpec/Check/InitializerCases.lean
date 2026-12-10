import VersoManual
import MojoGrimoire.Check.InitializerCases
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The fields of an accepted struct" =>

:::moduleDocs
:::

The receiver of an initializer starts blank, laid out field by field. This section gives what an accepted program says of the declared fields that make that layout possible.

:::readable MojoGrimoire.Check.checkFieldType MojoGrimoire.Check.validFieldType_of_check
*Definition: the test of a field's type.* Each declared field of a struct must have a valid type, so every field of a struct whose declarations pass has one.
:::

:::readable MojoGrimoire.Check.declaredFieldStruct_of_check MojoGrimoire.Check.acceptedFieldsDistinct
In an accepted program, a field of a struct type names a struct of the program, and the fields of each struct have distinct names.
:::

```pins
MojoGrimoire.Check.checkFieldType 13696680225487650079

MojoGrimoire.Check.validFieldType_of_check 18190809314624538918

MojoGrimoire.Check.declaredFieldStruct_of_check 7003249673935796728

MojoGrimoire.Check.acceptedFieldsDistinct 16441612017149246867
```
