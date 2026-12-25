import VersoManual
import MojoGrimoire.Comptime.HeldMembers
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Lists of members that a trait fixes: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.moves MojoGrimoire.Comptime.givesAway MojoGrimoire.Comptime.refuseKept
*Rule: it must be given away.* It is not known how the values of `List[T.E]` end. So
a variable or a `var` parameter of that type that no statement returns or moves
is `missingExplicitDestruction`.
:::

:::readable MojoGrimoire.Comptime.sourceOf MojoGrimoire.Comptime.refuseOther
*Rule: it is a type of its own.* A variable that holds a `List[Int]` does not convert
to a `List[T.E]`, also where a trait fixes `E` as `Int`: `typeMismatch`.
:::

:::readable MojoGrimoire.Comptime.refuseOperands
*Rule: no operator compares it.* `==`, `!=` and `in` need elements that can be compared,
which is not known of `T.E`: `unprovenConstraint`.
:::

```pins
```
