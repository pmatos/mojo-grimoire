import VersoManual
import MojoGrimoire.Parse.DTypeSource
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The type DType: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.dtypeSource MojoGrimoire.Parse.usesDType MojoGrimoire.Parse.withDType
*Rule: `DType` is a type like others.* A value of `DType` names a number type.
It is copied implicitly, kept in variables, fields, lists and optional values,
passed and returned, compared with `==` and `!=`, and used as a key:

```
def pick(wide: Bool) -> DType:
    if wide:
        return .int64
    return DType.int8

def main():
    var ds = [DType.bool, pick(True)]
    ds[0] = .float32
    print(ds, ds[0] == .float32, repr(ds[1]))
```

This prints `[float32, int64] True DType.int64`. A program gets a value only from
`DType.int8` and its like: `DType()` is `noMatchingInit`. Two values have no
order, and `Int(d)` is `noMatchingInit`. A program that declares a `DType` of
its own has that one alone.
:::

:::readable MojoGrimoire.Parse.withStructs MojoGrimoire.Core.Program.withOwnStruct MojoGrimoire.Parse.withEllipsisType
*Definition: types of the library in a program.* The declarations of such a type stand after
those of the program, so an error in the program is found first. `DType` and `SIMDLength`
are left out of a program that declares the name itself. The type of
`...` is there when a `...` is a value.
:::

:::readable MojoGrimoire.Parse.dtypeAnswer? MojoGrimoire.Parse.dtypeQuestions
*Definition: questions about a number type.* `d.is_integral()`,
`d.is_signed()` and `d.is_unsigned()` ask for the integer types, and
`d.is_floating_point()` for all types with fractions, which are signed too.
`d.is_half_float()` holds for `float16` and `bfloat16`, and `d.is_float8()` for
the types of eight bits. `d.is_numeric()` holds for every type but `bool` and
`float4_e2m1fn`. For `bool` each answer is `False`.
:::

```pins
MojoGrimoire.Parse.dtypeSource 8523240204555111880

MojoGrimoire.Parse.usesDType 7717183010958710956

MojoGrimoire.Parse.withDType 11229774878942914254

MojoGrimoire.Parse.dtypeAnswer? 8294511425302636061

MojoGrimoire.Parse.dtypeQuestions 14238606839566529253

MojoGrimoire.Parse.withStructs 15119345194607086710
MojoGrimoire.Parse.withEllipsisType 1667408154045621006
MojoGrimoire.Core.Program.withOwnStruct 13650166742592031863
```
