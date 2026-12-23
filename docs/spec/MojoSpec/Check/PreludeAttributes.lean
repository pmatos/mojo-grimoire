import VersoManual
import MojoGrimoire.Check.PreludeAttributes
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders
`MojoGrimoire.Check.PreludeAttributes` (ADR-2026-11-15-2030). Each block
explains declarations of that module and pins their fingerprint; the build
fails when the Lean changes under it.
-/

#doc (Manual) "Attributes of the type List: readable blocks" =>

:::moduleDocs
:::

The type `List` of the standard library's prelude, written without its
element type, has attributes. Where the program declares nothing named
`List`, `List.a` is a field of that type. Reading or assigning a name $`a`
that the type lacks is `unknownAttribute`, and assigning to one of its
members is `immutablePlace`.

:::readable MojoGrimoire.Check.listImmutableMembers
*Definition: members of `List`.* The members of `List` that an assignment
may not change are these 60 attributes, among them `append`, `copy`,
`pop`, `__len__` and `__getitem__`. An assignment to one of them,
augmented or not, is "expression must be mutable".
:::

:::readable MojoGrimoire.Check.listAttributes
*Definition: attributes of `List`.* The attributes of `List` are its
members and 7 more: `IteratorOwnedType`, `IteratorType`, `_NichedField`,
`_PointerType`, `T`, `_len` and `_storage`. Every other name is missing from
the type.
:::

:::readable MojoGrimoire.Check.missingAttrRoot MojoGrimoire.Check.missingAttrOf
*Definition: the root of a field of a type.* The field $`a` of the type
$`n` stands under the root $`\&n.a`, which no program can write, since no
name of a program holds `&`. The root determines $`n` and $`a`.
:::

:::readable MojoGrimoire.Check.unknownName
*Definition: the error of a name that is not in scope.* A name that nothing
in scope has is `unknownVariable`. The root of a field of a type is instead
`immutablePlace` for a member of `List`, which only an assignment names,
and `unknownAttribute` for a name that the type lacks. The error is
reported where and when the name is looked up, so an earlier error comes
first: in `var a = zz + List.x` it is the unknown `zz`, and in
`List.x = zz` the missing field.
`None` is a value with no attributes, so a use of it as one is
`unknownAttribute`. An overloaded function of the prelude, such as `max`, is
no value either, and a use of it as one is `ambiguousCall`.
:::

```pins
MojoGrimoire.Check.listImmutableMembers 3287208430263454305

MojoGrimoire.Check.listAttributes 10968984374379403712

MojoGrimoire.Check.missingAttrRoot 9415310379661614084

MojoGrimoire.Check.missingAttrOf 16562896680087217314

MojoGrimoire.Check.unknownName 4477203387272378888
```
