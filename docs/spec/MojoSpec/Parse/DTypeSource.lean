import VersoManual
import MojoGrimoire.Parse.DTypeSource
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The type DType: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.dtypeSource MojoGrimoire.Parse.dtypeField MojoGrimoire.Parse.isLibraryDType MojoGrimoire.Parse.usesDType MojoGrimoire.Parse.withDType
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

:::readable MojoGrimoire.Parse.dtypeAnswer? MojoGrimoire.Parse.dtypeQuestions
*Definition: questions about a number type.* `d.is_integral()`,
`d.is_signed()` and `d.is_unsigned()` ask for the integer types, and
`d.is_floating_point()` for all types with fractions, which are signed too.
`d.is_half_float()` holds for `float16` and `bfloat16`, and `d.is_float8()` for
the types of eight bits. `d.is_numeric()` holds for every type but `bool` and
`float4_e2m1fn`. For `bool` each answer is `False`.
:::

```pins
MojoGrimoire.Parse.dtypeSource 6336335687412820263

MojoGrimoire.Parse.dtypeField 11768532838486161227

MojoGrimoire.Parse.isLibraryDType 3331576697437077133

MojoGrimoire.Parse.usesDType 7717183010958710956

MojoGrimoire.Parse.withDType 8309697258308674611

MojoGrimoire.Parse.dtypeAnswer? 8294511425302636061

MojoGrimoire.Parse.dtypeQuestions 14238606839566529253
```
