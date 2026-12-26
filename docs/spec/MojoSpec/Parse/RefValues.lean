import VersoManual
import MojoGrimoire.Parse.RefValues
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Parse.RefValues`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "References bound to values: readable blocks" =>

:::moduleDocs
:::

A `ref` binding given a value, such as `ref y = mk()` or `ref y = T(5)`,
binds a temporary of its own that holds the value, as `var y = mk()`
would: the binding may change it, and it dies after the binding's last
use. A value of a register-passable type, `Int`, `Bool` or a
register-passable struct, that a function, a method or an initializer
returns has no memory origin, and so does a literal or an operator's
result: `ref y = 5` is `escapingReference`. An explicit copy of such a
value, `ref y = k.copy()`, and the result of a generic function are
held as any other value.

:::readable MojoGrimoire.Parse.TyEnv.valueTemporary
*Rule: values that a reference holds.* A `ref` binding holds as a
temporary an explicit copy, also `T(copy=x)` and `T(move=x^)`, or the result of a call or a method call
that returns a value whose type is known and is not a range. It holds a list literal and a tuple, too, but no t-string. So `ref it = s.codepoints()` holds the iterator. A
register-passable result is held only when it is the result of a
generic function or of another call that gives it in memory, or a tuple or an `Optional` that is written out. A call that returns a reference and an element that a
list's method takes out follow the rules of references.
:::

```pins
MojoGrimoire.Parse.TyEnv.valueTemporary 9965332226546331808
```
