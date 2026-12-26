import VersoManual
import MojoGrimoire.Check.ListedOperators
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders
`MojoGrimoire.Check.ListedOperators` (ADR-2026-11-15-2030). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Operators in a list of traits: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.isTraitValue MojoGrimoire.Check.bitMethods MojoGrimoire.Check.listedOperator
*Rule: operators on types and traits.* The name of a type or a trait is a value of a type of its
own. Two traits joined by `&` are a trait again, and two types can be compared. Any other
operator is an error, that of its left operand:

- a trait has none, `missingMethod`: `Copyable & Int`;
- a type is no value that has it, `typeMismatch`, `Int & Copyable`, or lacks it, `missingMethod`,
  `Bool + Copyable`;
- a number fits no overload, `noMatchingMethod`, `1 & Copyable`, but a `Bool` and the operators on
  bits of a `Float64` have one form, `typeMismatch`, `True & Copyable`.
:::

:::readable MojoGrimoire.Check.ListedPart MojoGrimoire.Check.literalNamed MojoGrimoire.Check.ListedPart.run MojoGrimoire.Check.ListedPart.run.lacksImport MojoGrimoire.Check.operatorError?
*Rule: an entry with an operator.* The operands of an entry of a list of traits are read from the left,
each before its operator, and the first error counts:

```
struct S(Copyable & Int): ...     # missingMethod
struct S(Copyable & nosuch): ...  # unknownVariable
struct S(Int & S): ...            # recursiveStruct
struct S(1 + 1): ...              # valueAsType
```

An entry without an error is a value, which is no trait. `x in T` asks $`T` for its elements,
after both are read. A generic type of a module counts as declared once the file imports it.
:::

:::readable MojoGrimoire.Check.ListedPart.spelled MojoGrimoire.Check.listedPart?
*Definition: how a declaration keeps an entry.* Each operand and each operator is a text that tells what it is.
:::

```pins

MojoGrimoire.Check.isTraitValue 307627520450174629

MojoGrimoire.Check.bitMethods 7555072448706009703

MojoGrimoire.Check.listedOperator 12256631296344424586

MojoGrimoire.Check.ListedPart 16023479122984695717

MojoGrimoire.Check.literalNamed 17150697326924840153

MojoGrimoire.Check.ListedPart.run 2813791991458472821

MojoGrimoire.Check.ListedPart.run.lacksImport 14444985673928231588

MojoGrimoire.Check.operatorError? 15273931507673207406

MojoGrimoire.Check.ListedPart.spelled 1486405612281362975

MojoGrimoire.Check.listedPart? 14273618073548868096
```
