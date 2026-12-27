import VersoManual
import MojoGrimoire.Parse.TypeConstants
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "What a type alone gives" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.typeConstant? MojoGrimoire.Parse.TyEnv.typeConstant
*Definition: what a type alone gives.* Besides the flags, `Bool` gives its two bounds,
and a list, an array, a view and a pointer the type `T` of what they hold or show, the first three also the types of their
iterators. A list also gives the type of its pointer (`elementPointer`), and
`_InteriorOrigin`, which makes the origin of its elements from that of the list: a value
that a program may only discard. A `String` gives its numbers, such as `String.INLINE_CAPACITY`, and it and a literal the
type `Error` as `ConversionToPythonErrorType`. A literal gives its `value`,
and a view of a text its `origin` and `_kgen_niched_field_name`: values that a variable may hold and that have no use else.
The member `mut` of a view or a pointer says whether it may change what it shows, where its type tells: it is `False` for `s.as_imm()`. All of these may be named on a value too, which is not read: `x.MAX` is the
same as `Bool.MAX` for a `Bool` `x`, even after `x` was moved out.
:::

:::readable MojoGrimoire.Parse.namedPart? MojoGrimoire.Parse.TyEnv.parametricValue MojoGrimoire.Parse.TyEnv.namedKind MojoGrimoire.Parse.TyEnv.typeMemberValue MojoGrimoire.Parse.TyEnv.typeMemberValue.named MojoGrimoire.Parse.TyEnv.namesMember
*Rule: a member of a type as a value.* A method or a type named on a type of the
library, such as `Int.clamp` or `Int.device_type`, is a value of a type of its own. It
may be discarded, but it cannot be printed and has no members. A variable keeps a method,
but no type. An overloaded method is `ambiguousCall`. A generic type with its arguments has such members too: `Dict[Int, String].V` is `String`, and
`Dict[Int, String].keys` is a method that no variable keeps, since it has parameters of its own.
Without its arguments it has none.
:::

:::readable MojoGrimoire.Parse.TyEnv.keptCallOutside MojoGrimoire.Parse.TyEnv.typeMemberOutside
*Excluded members of types.* A call of a method through a generic type, such as `List[Int].append(xs, 3)`, is
outside the subset. So are one through a variable that keeps the method, and a constant that has no value here.
:::

```pins
MojoGrimoire.Parse.namedPart? 8690672734725629459

MojoGrimoire.Parse.TyEnv.parametricValue 12211516129109918722

MojoGrimoire.Parse.typeConstant? 11408932024229063256

MojoGrimoire.Parse.TyEnv.typeConstant 11650313787905321333

MojoGrimoire.Parse.TyEnv.namedKind 1121914904322009206

MojoGrimoire.Parse.TyEnv.typeMemberValue 9122305636798447599

MojoGrimoire.Parse.TyEnv.typeMemberValue.named 17406660255974056921

MojoGrimoire.Parse.TyEnv.namesMember 5774541888152758969

MojoGrimoire.Parse.TyEnv.typeMemberOutside 12001396686558794883

MojoGrimoire.Parse.TyEnv.keptCallOutside 11169180800883593629
```
