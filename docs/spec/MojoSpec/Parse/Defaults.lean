import VersoManual
import MojoGrimoire.Parse.Defaults
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-! The default comparison methods of Equatable and Comparable. -/

#doc (Manual) "Comparison defaults: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.comparisonDefaults
*Rule for default comparisons.* A struct that declares `Equatable`, or
`KeyElement`, which includes it, gets `__eq__` by comparing its fields. It gets `__ne__` by negating the result
of `__eq__`. A struct that declares `Comparable` is also `Equatable`.
It must implement `__lt__`. For operands $`a` and $`b`, the default for
$`a > b` is $`b < a`. The default for $`a ≤ b` negates $`b < a`, and the
default for $`a ≥ b` negates $`a < b`. Thus replacing `__gt__` leaves both
non-strict comparisons unchanged.
:::

:::readable MojoGrimoire.Parse.withDefaults MojoGrimoire.Parse.supplyComparisons
*Rule for overrides.* A source method with the trait signature replaces
the default of its name. A raising method with those operands and
result leaves the nonraising default in place. A declaration with a wrong operand count
retains its own diagnostic even when a default would supply the method.
Each remaining default follows the struct's
source members. A trait gets none. Operators and calls written by name can use these methods.
Without the trait, a declaration of `__eq__` supplies no `__ne__`.
:::

:::readable MojoGrimoire.Parse.TyEnv.comparisonTarget
*Rule for a comparison with another signature.* A source method whose
signature differs competes with the default at a source call. Both
candidates are scored by the usual argument rules. For example, a
`var self` method can win on a temporary where the default wins on a
variable. Two equally good candidates give `ambiguousCall` unless an
operator resolves by reflection. A comparison
inside a default uses the implementation of the trait signature.
:::

```pins
MojoGrimoire.Parse.comparisonDefaults 14078737764677228772

MojoGrimoire.Parse.withDefaults 2680039997896300807

MojoGrimoire.Parse.supplyComparisons 5728195215152346540

MojoGrimoire.Parse.TyEnv.comparisonTarget 7206393511902525161
```
