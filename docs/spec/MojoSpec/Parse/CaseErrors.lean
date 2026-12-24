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
- what a `union` that can be copied holds can be copied, else
  `uncopyableField`.
:::

```pins

MojoGrimoire.Parse.holdsCopyable 3732489383936921930

MojoGrimoire.Parse.caseTypeError 9212577197590887022

MojoGrimoire.Parse.withCases 5531876053432895949
```
