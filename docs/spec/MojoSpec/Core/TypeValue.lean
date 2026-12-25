import VersoManual
import MojoGrimoire.Core.TypeValue
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Core.TypeValue`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "The names of types as values: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Core.typeValueName MojoGrimoire.Core.typeValue? MojoGrimoire.Core.namedTy MojoGrimoire.Core.typeValueOf? MojoGrimoire.Core.isTypeValueTy MojoGrimoire.Core.typeValueDecl
*Rule: the name of a type as a value.* Where a value is expected, the name
of a type $`T` is a value of the type `AnyStruct[T]`. This type has no
fields, no methods and no traits. The name of a trait has such a type too.
What a program does with the value is checked by the rules for any other value:

- `print(Int)` is `notPrintable`, since the type is not `Writable`;
- `A + 1` is `missingMethod`, since the type has no `__add__`;
- `g(Int)`, where `g` takes an `Int`, is `typeMismatch`;
- `_ = Int` is accepted.

Only a constant can hold such a value, so `var t = Int` is `typeAsValue`.
:::

:::readable MojoGrimoire.Core.elementPointer
*Definition: the pointer of a list.* `List[T]._PointerType` is the type
`Pointer[T, MutUntrackedOrigin]`. A pointer that a program makes of an element,
`xs.unsafe_ptr()`, names the list as its origin, so it has another type and does not convert to this one.
:::

:::readable MojoGrimoire.Core.missingIter
A `for` over a value whose type has no `__iter__` is a call of that missing
method on the type.
:::

:::readable MojoGrimoire.Core.moduleValueName MojoGrimoire.Core.isModuleName
The name of an imported module is a value of a type of its own as well, by
the same rule. It has no operation at all.
:::

```pins

MojoGrimoire.Core.typeValueName 15499825122578721690

MojoGrimoire.Core.typeValue? 18169193860081960350

MojoGrimoire.Core.namedTy 12736243278602182729

MojoGrimoire.Core.typeValueOf? 11825360269690688977

MojoGrimoire.Core.isTypeValueTy 17146979905132894827

MojoGrimoire.Core.typeValueDecl 15848086098066935001

MojoGrimoire.Core.missingIter 11640734976606794880

MojoGrimoire.Core.moduleValueName 4860176513622303244

MojoGrimoire.Core.isModuleName 3482403789398034168

MojoGrimoire.Core.elementPointer 7573859906177059041
```
