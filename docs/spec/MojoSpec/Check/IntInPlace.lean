import VersoManual
import MojoGrimoire.Check.IntInPlace
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The in-place operators of Int" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.intInPlace MojoGrimoire.Check.intInPlaceOp MojoGrimoire.Check.intInPlaceSig
`Int` declares the in-place operators `__iadd__`, `__isub__` and `__imul__`
of `+=`, `-=` and `*=`. Each takes the `Int` it changes `mut` and the other
operand as an `Int`, and gives nothing. `s[i] += v` through the getter of a
struct calls the operator with the getter's call as its first operand: a
getter that returns a mutable reference gives the element itself, which the
operator changes, and a getter that returns a value gives a temporary that
the setter stores back. So the value must convert to `Int`: a value that
only `Int`'s `__radd__` would take does not fit.
:::

```pins
MojoGrimoire.Check.intInPlace 5636078330789012972

MojoGrimoire.Check.intInPlaceOp 18360061225736816121

MojoGrimoire.Check.intInPlaceSig 16629098421567073013
```
