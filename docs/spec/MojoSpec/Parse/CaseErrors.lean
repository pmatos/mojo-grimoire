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

:::readable MojoGrimoire.Parse.caseMemberError
*Rule: decorators and fields.* A decorator before a case is an
`invalidDecorator`, and a field of an `enum` an `invalidCase`. The first of
them in the text comes before every other error of the declaration.
:::

:::readable MojoGrimoire.Parse.caseShapeError MojoGrimoire.Parse.payloadError
*Rule: valid cases.* The first case that breaks one of these rules is reported,
with the first rule in this order:

- its name is not that of a case before it, else `duplicate`;
- a case of an `enum` has no parentheses, and one of a `union` has them, else
  `invalidCase`;
- no value has a name or a default, else `invalidCase`;
- each value is a type, else `valueAsType`, with no `var` or `ref` before it, else
  `invalidType`.
:::

:::readable MojoGrimoire.Parse.caseTypeError MojoGrimoire.Parse.withCases
*Rule: valid types with cases.* The first type with cases that breaks one of
these rules is reported, with the first rule in this order:

- its members and its cases are valid, by the two rules above;
- a case and a method do not have one name, else `duplicate`;
- a `union` does not hold itself, else `recursiveStruct`;
- an `enum` has no destructor and no copy initializer, else
  `traitConformance`;
- a case of a `union` does not hold a function, else `invalidCase`;
- each value that a `union` holds, from the first case on, can be destroyed
  without a call, else `invalidCase`, unless the `union` opts out of
  `Deinitable`; and it can be copied if the `union` can, else
  `uncopyableField`.
:::

```pins

MojoGrimoire.Parse.holdsCopyable 7901629504271255603

MojoGrimoire.Parse.caseTypeError 7474485282685045240

MojoGrimoire.Parse.withCases 5531876053432895949

MojoGrimoire.Parse.holdsUndying 2670832772732687623

MojoGrimoire.Parse.caseMemberError 10044721891374250987

MojoGrimoire.Parse.caseShapeError 14323655472947890893

MojoGrimoire.Parse.payloadError 17899083291961140390
```
