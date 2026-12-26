import VersoManual
import MojoGrimoire.Comptime.Levels
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Levels of inlining: readable blocks" =>

:::moduleDocs
:::

A decorator `@inline(e)` may compute its level, as in `@inline(LEVEL)` with a
constant `LEVEL`, or `@inline(l)` with a parameter in brackets
`l: InlineLevel`.

:::readable MojoGrimoire.Comptime.levelOf? MojoGrimoire.Comptime.namedLevels
*Rule: the value of a level.* The expression is computed as a constant of the type
`InlineLevel`, in the scope of the declaration, once for each set of values of the
parameters in brackets. A value of another type is `typeMismatch`, so
`@inline(3)` is an error. The level found takes the place of the expression, and
the rules for decorators then see it as if it were written there.
Errors in the expression are those of the declaration, whether or not anything
calls it. Where the level depends on a parameter in brackets, the declaration
itself is checked without the decorator, and so is a function inside another.
:::

:::readable MojoGrimoire.Comptime.memberOperand
*Rule: a member of the expected type.* In `@inline(e)` and `abi(e)` the type of $`e` is known, so `.x`
stands for its member, `.always` for `InlineLevel.always`, also in parentheses and in the
arms of a conditional.
:::

:::readable MojoGrimoire.Comptime.conventionOf? MojoGrimoire.Comptime.conventionSteps MojoGrimoire.Comptime.conventionOperand MojoGrimoire.Comptime.namedConvention
*Rule: the value of an `abi`.* In `def f() abi(e)`, the expression $`e` is computed as a
constant of the type `CallingConvention`, in the scope of the declaration. A literal with
the name of a convention converts to it, also as an arm of a conditional or as the value of
a constant declared without a type:
```
comptime K = "C"

def f(x: Int) abi(K) -> Int:
    return x

def main():
    var g: def(Int) thin abi("C") -> Int = f
    print(g(1))
```

A value of any other type is `typeMismatch`. The type of the function
needs the convention, so $`e` has one value for every use of the function. Where it
depends on a parameter in brackets, the program is outside the subset, and so is a
function that is marked `raises` and has the convention of C.
:::

```pins
MojoGrimoire.Comptime.memberOperand 14097590833548394097

MojoGrimoire.Comptime.conventionOf? 3432847976676934035

MojoGrimoire.Comptime.conventionSteps 10391999160698399889

MojoGrimoire.Comptime.conventionOperand 16599500283816629434

MojoGrimoire.Comptime.namedConvention 14795936993292558089

MojoGrimoire.Comptime.levelOf? 999306966951961487

MojoGrimoire.Comptime.namedLevels 11067191488679249980
```
