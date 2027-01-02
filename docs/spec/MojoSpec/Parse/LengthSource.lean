import VersoManual
import MojoGrimoire.Parse.LengthSource
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The type SIMDLength: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.lengthSource MojoGrimoire.Parse.usesLength MojoGrimoire.Parse.withLength
*Rule: `SIMDLength` is a type like others.* The member `length` of a vector or a number is
a `SIMDLength`, and so is a parameter `W: SIMDLength` where the running program uses it.
It is copied implicitly, kept in variables and lists, passed and returned:

```
def half[W: SIMDLength](v: SIMD[DType.int32, W]) -> SIMDLength:
    var n = v.length
    n >>= 1
    return n

def main():
    var n = half(SIMD[DType.int32, 8](1))
    print(Int(n), n + 1 == 5, n % 3)
```

This prints `4 True 1`. It has a unary `-`, and of the augmented operators `*=`
and `>>=`. It has no text: `print(n)` is `notPrintable`. It is no key of a
dictionary, and a condition cannot be one. `SIMDLength()` is `noMatchingInit`.
The value of an `AddressSpace` is one too, so a program that names that type has both, as has one that names a complex number or a function for lanes of memory, such as `masked_load`.
It is an `Indexer`, so it is an index, and `index(n)` gives it as an `Int`.
:::

```pins
MojoGrimoire.Parse.lengthSource 5282283480259312048

MojoGrimoire.Parse.usesLength 17460326332540359058

MojoGrimoire.Parse.withLength 8751128765324725970
```
