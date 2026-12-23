import VersoManual
import MojoGrimoire.Check.IntInPlace
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The in-place operators of numbers" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.inPlaceMethod MojoGrimoire.Check.inPlaceOps
*Definition: the method of an in-place operator.* `+=` calls `__iadd__`, and
likewise each of the other operators that compute has an in-place form,
whose method has an `i` before the operation: `<<=` calls `__ilshift__`.
:::

:::readable MojoGrimoire.Check.numInPlace MojoGrimoire.Check.numInPlaceOp MojoGrimoire.Check.numInPlaceSig
*Definition: in-place operators of numbers.* The in-place operator of a
number type takes the number it changes `mut` and the other operand, and
gives nothing. The other operand has the same type, but the exponent of
`**=` has an integer type of its own. `s[i] += v` through the getter of a
struct calls the operator with the getter's call as its first operand: a
getter that returns a mutable reference gives the element itself, which the
operator changes, and a getter that returns a value gives a temporary that
the setter stores back. So the value must convert to the number's type: a
value that only the `__radd__` of an `Int` would take does not fit.
:::

```pins
MojoGrimoire.Check.inPlaceMethod 13222085988247582942

MojoGrimoire.Check.inPlaceOps 18136831463327724060

MojoGrimoire.Check.numInPlace 11604476635480508402

MojoGrimoire.Check.numInPlaceOp 4083509649940454311

MojoGrimoire.Check.numInPlaceSig 13492585375992254701
```
