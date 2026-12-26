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

:::readable MojoGrimoire.Core.methodValueOf MojoGrimoire.Core.methodValue? MojoGrimoire.Core.heldMethod?
*Rule: a method of a type as a value.* `Int.copy` names a method and not a type, so it
is a value like a function. Its type is its own, and is copied implicitly:

```
var a = Int.copy
var b = a          # a copy
var c = (a, 1)     # a tuple holds it
```

It is not `Writable`, has no members and no subscript, and no other type converts
to it.
:::

:::readable MojoGrimoire.Core.elementPointer
*Definition: the pointer of a list.* `List[T]._PointerType` is the type
`Pointer[T, MutUntrackedOrigin]`. A pointer that a program makes of an element,
`xs.unsafe_ptr()`, names the list as its origin, so it has another type and does not convert to this one.
:::

:::readable MojoGrimoire.Core.literalValueName MojoGrimoire.Core.originValueName MojoGrimoire.Core.isMemberValue MojoGrimoire.Core.isOriginGenerator
The member `value` of a literal of a text, `"ab".value`, is a value of a type of its own too, and so is the member `origin` of a view of a text. A variable may hold it, a
copy of it is implicit and a transfer leaves it in place, but it has no attributes and no operators. `String._InteriorOrigin`
is an origin that takes parameters: it exists only at compile time, so a variable that would hold it
is `notMaterializable`.
:::

:::readable MojoGrimoire.Core.originValues
*Rule: an origin as a value.* `ImmAnyOrigin` and the other origins that the prelude names are values too, all of one type. A
variable, a list or a tuple may hold one, a copy of it is implicit and a transfer leaves it in place. Nothing reads it: it is
not `Writable`, and it has no attributes, no operators and no call. A variable that holds one is no origin,
so `Pointer[Int, o]` is `valueAsType` for a variable `o`.
:::

:::readable MojoGrimoire.Core.openTypeName MojoGrimoire.Core.openTypeValue? MojoGrimoire.Core.wholeTypeValue?
*Rule: the name of a generic type as a value.* `List[Int]` is the name of a type
like `Int`. `List` alone is a value too, but of a type that is not
complete. So it fits in fewer places: `List == List` is `invalidType`, where
`List[Int] == List[Int]` is `True`, and `(List, 1)` is `typeAsValue`.
A subscript gives a generic type its parameters, so `List[Int][0]`, which has
them already, is `arityMismatch`.
:::

:::readable MojoGrimoire.Core.openFunctionName MojoGrimoire.Core.openFunction?
*Rule: a function without its parameters as a value.* After `def f[n: Int](x: Int) -> Int`, `f[3]` is a
function that a variable can keep. `f` alone is a value too, of a type of its own that has no
traits, no methods and no members, and that converts to no other type. The error is that of what is done
with it:

- `var g = f`, `[f, f]` and `(f, 1)` would keep it, which is `arityMismatch`;
- `apply(f)`, where `apply` takes a function or an `Int`, is `typeMismatch`;
- `print(f)` is `notPrintable`, and `f + 1` and `if f:` are `missingMethod`;
- `f.copy()` is `unknownAttribute`, and `f^` is `transferFromElement`;
- `_ = f` and `f` as a statement are accepted.

A method with parameters after its type, `S.m`, follows the same rule. A name that several functions
have is `ambiguousCall` instead.
:::

:::readable MojoGrimoire.Core.genericMethods MojoGrimoire.Core.libraryMethods
An operator on the name of a type that has the method, as `List[Int] + 1`, is
`typeMismatch`, because the name is no value of the type. Where the type lacks the
method it is `missingMethod`. A `for` over the name of a type of the library with an
`__iter__` is `noMatchingMethod`.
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
MojoGrimoire.Core.typeValueName 8428958932151681923

MojoGrimoire.Core.typeValue? 18169193860081960350

MojoGrimoire.Core.namedTy 12536845015655734894

MojoGrimoire.Core.typeValueOf? 17339236718876981187

MojoGrimoire.Core.isTypeValueTy 3074415598271298816

MojoGrimoire.Core.typeValueDecl 1654357287215828500


MojoGrimoire.Core.literalValueName 5402411766543592601

MojoGrimoire.Core.isOriginGenerator 5927850256649036369

MojoGrimoire.Core.originValues 8044570299918312529

MojoGrimoire.Core.missingIter 11640734976606794880

MojoGrimoire.Core.moduleValueName 4860176513622303244

MojoGrimoire.Core.isModuleName 3482403789398034168

MojoGrimoire.Core.openTypeName 1299235673387022454

MojoGrimoire.Core.openTypeValue? 16516564067559415731

MojoGrimoire.Core.wholeTypeValue? 1693484005017389081

MojoGrimoire.Core.genericMethods 13296612881676556460

MojoGrimoire.Core.libraryMethods 9395222255870994992

MojoGrimoire.Core.methodValueOf 11350938737028919897

MojoGrimoire.Core.methodValue? 8084775366231148580

MojoGrimoire.Core.heldMethod? 5827932860243462811

MojoGrimoire.Core.elementPointer 7573859906177059041

MojoGrimoire.Core.originValueName 8177529056560965037

MojoGrimoire.Core.isMemberValue 6998277689150153741

MojoGrimoire.Core.openFunctionName 9558994944468531609

MojoGrimoire.Core.openFunction? 14734903885452008379
```
