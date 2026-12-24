import VersoManual
import MojoGrimoire.Core.DType
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The number behind a DType: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Core.dtypeCode MojoGrimoire.Core.dtypeCodeValue MojoGrimoire.Core.dtypeField MojoGrimoire.Core.isLibraryDType
*Definition: codes of number types.* Each number type has a code from $`1` to
$`145`. A value of `DType` hashes as the `UInt8` with the code of the type that
it names, so `hash(DType.int8)` is `hash(UInt8(135))`. Nothing else in a
program shows a code.
:::

```pins
MojoGrimoire.Core.dtypeCode 11693587974292500741

MojoGrimoire.Core.dtypeCodeValue 4685043488941326094

MojoGrimoire.Core.dtypeField 11768532838486161227

MojoGrimoire.Core.isLibraryDType 3331576697437077133
```
