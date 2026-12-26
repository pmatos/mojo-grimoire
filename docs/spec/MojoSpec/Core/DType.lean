import VersoManual
import MojoGrimoire.Core.DType
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The number behind a DType: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Core.namedOnlyDTypes MojoGrimoire.Core.dtypeCodes MojoGrimoire.Core.memberCode?
*Definition: the members of `DType`.* Each number type is a member under its name.
Three more, `float8_e3m4`, `float6_e2m3fn` and `float6_e3m2fn`, name floating-point
types of which a program can make no number. As values of `DType` they are like the others.
A number type of C is a member too, with the code of the type that it is equal to.
:::

:::readable MojoGrimoire.Core.dtypeCode MojoGrimoire.Core.dtypeCodeValue MojoGrimoire.Core.dtypeField MojoGrimoire.Core.isLibraryDType
*Definition: codes of number types.* Each number type has a code from $`1` to
$`145`. A value of `DType` hashes as the `UInt8` with the code of the type that
it names, so `hash(DType.int8)` is `hash(UInt8(135))`. Nothing else in a
program shows a code.
:::

```pins
MojoGrimoire.Core.dtypeCode 15102556562185422154

MojoGrimoire.Core.dtypeCodeValue 4685043488941326094

MojoGrimoire.Core.dtypeField 11768532838486161227

MojoGrimoire.Core.isLibraryDType 3331576697437077133

MojoGrimoire.Core.namedOnlyDTypes 16490727891958601474

MojoGrimoire.Core.dtypeCodes 12332365358090518367

MojoGrimoire.Core.memberCode? 15119749599496435846
```
