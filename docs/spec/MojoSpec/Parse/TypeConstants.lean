import VersoManual
import MojoGrimoire.Parse.TypeConstants
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "What a type alone gives" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.triviallyFlag
*Definition: trivial copies, moves and destructions.* Each of the three is trivial
for a number, a `Bool`, a literal of a text and a view. A `String`, a list and an `Error` have a trivial move
only. For an array it is trivial when it is for the elements, and for a struct when it is for
every field, unless the struct declares its own copy initializer, move initializer or
`__deinit__`. So with

```
struct S(Copyable):
    var name: String
```

`S.__unsafe_is_trivially_movable` is `True` and `S.__unsafe_is_trivially_copyable` is
`False`.
:::

:::readable MojoGrimoire.Parse.typeConstant? MojoGrimoire.Parse.TyEnv.typeConstant
*Definition: what a type alone gives.* Besides the flags, `Bool` gives its two bounds,
and a list and an array the type `T` of their elements and the types of their
iterators. A list also gives the type of its pointer (`elementPointer`), and
`_InteriorOrigin`, which makes the origin of its elements from that of the list: a value
that a program may only discard. A `String` gives its numbers, such as `String.INLINE_CAPACITY`, and it and a literal the
type `Error` as `ConversionToPythonErrorType`. All of these may be named on a value too, which is not read: `x.MAX` is the
same as `Bool.MAX` for a `Bool` `x`, even after `x` was moved out.
:::

:::readable MojoGrimoire.Parse.TyEnv.namedKind MojoGrimoire.Parse.TyEnv.typeMemberValue MojoGrimoire.Parse.TyEnv.typeMemberValue.named MojoGrimoire.Parse.TyEnv.namesMember
*Rule: a member of a type as a value.* A method or a type named on a type of the
library, such as `Int.clamp` or `Int.device_type`, is a value of a type of its own. It
may be discarded, but it cannot be printed and has no members. An overloaded method is
`ambiguousCall`.
:::

:::readable MojoGrimoire.Parse.memberValueOutside MojoGrimoire.Parse.TyEnv.typeMemberOutside
*Excluded members of types.* A method of a type, or an origin, that a variable or an
argument keeps is outside the subset. So are a call of a method through its type,
such as `Int.clamp(5, 1, 3)`, and a constant that has no value here.
:::

```pins
MojoGrimoire.Parse.triviallyFlag 17523921170266618254

MojoGrimoire.Parse.typeConstant? 9471764093414979257

MojoGrimoire.Parse.TyEnv.typeConstant 165583800883286575

MojoGrimoire.Parse.TyEnv.namedKind 3983910721515608392

MojoGrimoire.Parse.TyEnv.typeMemberValue 5888155994682608908

MojoGrimoire.Parse.TyEnv.typeMemberValue.named 17406660255974056921

MojoGrimoire.Parse.TyEnv.namesMember 5774541888152758969

MojoGrimoire.Parse.memberValueOutside 15016034920376985006

MojoGrimoire.Parse.TyEnv.typeMemberOutside 17469970785048325806
```
