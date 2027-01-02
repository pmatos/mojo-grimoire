import VersoManual
import MojoGrimoire.Parse.DTypeSource
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The type DType: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.dtypeSource MojoGrimoire.Parse.usesDType MojoGrimoire.Parse.usesAnyVector MojoGrimoire.Parse.withDType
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
A program that names a complex number has the type too, as such a number names the type of its
parts, and so has one that names a number helper such as `iota`.
:::

:::readable MojoGrimoire.Parse.withStructs MojoGrimoire.Core.Program.withOwnStruct MojoGrimoire.Parse.withEllipsisType
*Definition: types of the library in a program.* The declarations of such a type stand after
those of the program, so an error in the program is found first. `DType` and `SIMDLength`
are left out of a program that declares the name itself. The type of
`...` is there when a `...` is a value.
:::

:::readable MojoGrimoire.Parse.floatAnswer? MojoGrimoire.Parse.dtypeAnswer? MojoGrimoire.Parse.dtypeQuestions
*Definition: questions about a number type.* `d.is_integral()`,
`d.is_signed()` and `d.is_unsigned()` ask for the integer types, and
`d.is_floating_point()` for all types with fractions, which are signed too.
`d.is_half_float()` holds for `float16` and `bfloat16`, and `d.is_float8()` for
the types whose name begins with it. `d.is_numeric()` holds for every type but `bool` and
the floating-point types of fewer than eight bits. For `bool` each answer is `False`.
:::

:::readable MojoGrimoire.Parse.floatWidths MojoGrimoire.Parse.floatWidth? MojoGrimoire.Parse.widthMethods MojoGrimoire.Parse.widthSource
*Rule: the parts of a floating-point type.* Four static methods take a floating-point
type in brackets. For a type with exponents of $`e` bits and fractions of $`f`,
`DType.exponent_width[dt]()` is $`e`, `DType.mantissa_width[dt]()` is $`f` and
`DType.max_exponent[dt]()` is $`2^{e-1}`. `DType.exponent_bias[dt]()` is one less than
that, but the same for a type whose name ends in `uz`, which has no negative zero:

```
def main():
    print(DType.exponent_width[.float32](), DType.mantissa_width[.float32]())
    print(DType.max_exponent[.float32](), DType.exponent_bias[.float32]())
```

This prints `8 23` and `128 127`. For an integer type, `bool`, `float8_e3m4` and
`float8_e8m0fnu` the call is `violatedConstraint`.
:::

:::readable MojoGrimoire.Parse.namedSource
*Definition: a type from its name.* `DType._from_str(s)` gives an optional value: the
member that the text $`s` names, as `int8` or `DType.int8`, and none for another text.
:::

```pins
MojoGrimoire.Parse.dtypeSource 14713396254084544584

MojoGrimoire.Parse.usesDType 6946150292947180301

MojoGrimoire.Parse.withDType 18399805414426084430

MojoGrimoire.Parse.dtypeAnswer? 13299803546460698421

MojoGrimoire.Parse.dtypeQuestions 14238606839566529253

MojoGrimoire.Parse.withStructs 15119345194607086710

MojoGrimoire.Parse.withEllipsisType 1667408154045621006

MojoGrimoire.Core.Program.withOwnStruct 3075728901308837394

MojoGrimoire.Parse.floatAnswer? 5152496060788947495

MojoGrimoire.Parse.floatWidths 5672324101668526498

MojoGrimoire.Parse.floatWidth? 3324981659046642814

MojoGrimoire.Parse.widthMethods 17187737342861290887

MojoGrimoire.Parse.widthSource 17533882529400417782

MojoGrimoire.Parse.namedSource 12661859828583317394

MojoGrimoire.Parse.usesAnyVector 10791416299735790771
```
