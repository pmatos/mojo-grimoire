import VersoManual
import MojoGrimoire.Parse.CaseErrors
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Valid declarations of an enum and a union" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.holdsCopyable
*Definition: what a case can hold.* A case of a `union` that can be copied
holds only values that can be copied. A tuple, an optional value, a list and an
array can be when what they hold can, and a vector always can.
:::

:::readable MojoGrimoire.Parse.holdsUndying
*Definition: a value that only a call destroys.* It has a type that is not
`Deinitable`, or it is a tuple, an optional value, a list or an array that
holds such a value.
:::

:::readable MojoGrimoire.Parse.caseTypeError MojoGrimoire.Parse.withCases
*Rule: valid types with cases.* The first type with cases that breaks one of
these rules is reported, with the first rule in this order:

- two cases, or a case and a method, with one name are a `duplicate`;
- a value of a case has a type and no name, else `invalidCase`;
- the cases of an `enum` have no parentheses, and those of a `union` have
  them, else `invalidCase`;
- a `union` does not hold itself, else `recursiveStruct`;
- an `enum` has no fields, else `invalidCase`, and no destructor and no copy
  initializer, else `traitConformance`;
- a case of a `union` does not hold a function, else `invalidCase`;
- each value that a `union` holds, from the first case on, can be destroyed
  without a call, else `invalidCase`, unless the `union` opts out of
  `Deinitable`; and it can be copied if the `union` can, else
  `uncopyableField`.
:::

```pins

MojoGrimoire.Parse.holdsCopyable 3732489383936921930

MojoGrimoire.Parse.caseTypeError 13421758533407141925

MojoGrimoire.Parse.withCases 5531876053432895949

MojoGrimoire.Parse.holdsUndying 2670832772732687623
```
