import VersoManual
import MojoGrimoire.Parse.AssertCalls
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Calls of asserts" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.TyEnv.assertCall MojoGrimoire.Parse.locationTy
*Rule: the types that the asserts take.* `assert_equal` and `assert_not_equal` take two
values of a type that is `Equatable` and that `print` can write. `assert_true` and
`assert_false` take one that can be tested for truth, and `assert_almost_equal` two
floating-point numbers. A message may follow, which is a `String`. `location=` takes an
`Optional[SourceLocation]`, so a `SourceLocation` or `None` too.
:::

:::readable MojoGrimoire.Parse.TyEnv.assertedCall
*Rule: an assert that no declaration takes.* `assert_equal` has several declarations, so a call
that none of them takes is `noMatchingInit`. Each of the others has one: the wrong number of
arguments is `arityMismatch`, and a value, a message or a place of another type is
`typeMismatch`.
:::

```pins
MojoGrimoire.Parse.TyEnv.assertCall 6809229770449781880

MojoGrimoire.Parse.locationTy 15358106762986419283

MojoGrimoire.Parse.TyEnv.assertedCall 4965894970045032650
```
