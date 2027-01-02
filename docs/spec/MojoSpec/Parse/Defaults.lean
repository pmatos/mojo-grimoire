import VersoManual
import MojoGrimoire.Parse.Defaults
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-! The default methods of Equatable, Comparable and Identifiable. -/

#doc (Manual) "Comparison defaults: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.comparisonDefaults
*Rule for default comparisons.* A struct that declares `Equatable`, or
a trait that inherits it, as `KeyElement` does, gets `__eq__` by comparing its fields. It gets `__ne__` by negating the result
of `__eq__`. A struct that declares `Comparable` is also `Equatable`.
It must implement `__lt__`. For operands $`a` and $`b`, the default for
$`a > b` is $`b < a`. The default for $`a ≤ b` negates $`b < a`, and the
default for $`a ≥ b` negates $`a < b`. Thus replacing `__gt__` leaves both
non-strict comparisons unchanged. A struct that declares `Identifiable`
must implement `__is__` and gets `__isnot__`, which negates it. Without the
trait neither gives the other.
:::

:::readable MojoGrimoire.Parse.withDefaults MojoGrimoire.Parse.supplyComparisons MojoGrimoire.Parse.comparisonNames
*Rule for overrides.* A source method with the trait signature replaces
the default of its name, also when it is one of several overloads. The trait
calls the one with its signature, whichever is written first. A raising method with those operands and
result leaves the nonraising default in place. A declaration with a wrong operand count
retains its own diagnostic even when a default would supply the method.
Each remaining default follows the struct's
source members. A trait gets none. Operators and calls written by name can use these methods.
Without the trait, a declaration of `__eq__` supplies no `__ne__`.
:::

:::readable MojoGrimoire.Parse.TyEnv.operatorTarget
*Rule for an operator with several methods.* A struct may declare the method
of an operator more than once, or with a type parameter. The operator calls the
one that a call `a.__add__(b)` would choose. A default competes too: a source method whose
signature differs competes with the default at a source call. Both
candidates are scored by the usual argument rules. For example, a
`var self` method can win on a temporary where the default wins on a
variable. Two equally good candidates give `ambiguousCall` unless an
operator resolves by reflection. A comparison
inside a default uses the implementation of the trait signature.
:::

:::readable MojoGrimoire.Parse.TyEnv.operandCall MojoGrimoire.Parse.TyEnv.identity
*Rule for identity.* `a is b` calls `a.__is__(b)` and `a is not b` calls
`a.__isnot__(b)`, by the rule of overloads. Neither has a reflected form. On
an optional value they test for `None`. The type of a chain of comparisons is that
of its first one. A form of inline MLIR has the type that its own rules give.
:::

```pins
MojoGrimoire.Parse.comparisonDefaults 4178681077280864874

MojoGrimoire.Parse.withDefaults 712182239554573119

MojoGrimoire.Parse.supplyComparisons 8276720929071545259

MojoGrimoire.Parse.TyEnv.operatorTarget 8691498264333035162

MojoGrimoire.Parse.comparisonNames 14556801257091309351

MojoGrimoire.Parse.TyEnv.operandCall 7287815386955517378

MojoGrimoire.Parse.TyEnv.identity 10239265289088407047
```
