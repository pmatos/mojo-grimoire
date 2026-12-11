import VersoManual
import MojoGrimoire.Soundness.ScalarExclusive
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Validating the exclusivity of the `mut` arguments of a call" =>

:::moduleDocs
:::

Two variables passed `mut` clash exactly when they reach the same
whole variable. Passing both a reference and its origin to `mut`
parameters is therefore rejected, as is passing two references to
the same variable.

:::readable MojoGrimoire.Soundness.ScalarCheck.exclusiveGo MojoGrimoire.Soundness.ScalarCheck.exclusiveMut
The locations passed to a call include those of the `mut` arguments
in order. Each such location must be disjoint from every later
location, including the locations of all later `mut` arguments.
Consequently the variables reached by the `mut` arguments are pairwise
distinct. Two read-only arguments may borrow the same struct.
:::

```pins
MojoGrimoire.Soundness.ScalarCheck.exclusiveGo 10262104133041647672

MojoGrimoire.Soundness.ScalarCheck.exclusiveMut 954118036411524015
```
