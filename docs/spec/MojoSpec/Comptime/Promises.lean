import VersoManual
import MojoGrimoire.Comptime.Promises
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "What bounds promise: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.boundedType
*Definition: archetypes.* A type parameter `T: K & L` stands as a type of
which only the bounds are known: it has the members that `K` and `L` promise. A
value of it is copied, moved or destroyed only when a bound says so. It is made
as the initializers say that `K` and `L` ask for, and with no argument when a
bound is `Defaultable`. Where `K` and `L` ask for methods of one name with other
types of parameters, it has them all.
:::

:::readable MojoGrimoire.Comptime.Offered MojoGrimoire.Comptime.ownedType MojoGrimoire.Comptime.Offered.agree
*Definition: methods that agree.* Two traits that ask for a method with the same
parameters ask for one method when the results are written alike too. There,
`Self.E` is the member `E` of the trait that declares it: the members of two
traits are two, also when both are `Int`. In a parameter a member with a known
type is that type. Methods with parameters in brackets must have the same names
and bounds there.
:::

:::readable MojoGrimoire.Comptime.writeBounds MojoGrimoire.Comptime.declareBounded
*Rule: the methods of a type parameter.* A value of the type `T: P & Q` has all
the methods that `P` and `Q` ask for or give. Where two of them fit the same
calls and do not agree, a call of either is `ambiguousCall`, whatever the struct
has.
:::

:::readable MojoGrimoire.Comptime.askedCall MojoGrimoire.Comptime.promised MojoGrimoire.Comptime.askedFamily? MojoGrimoire.Comptime.askedValue
*Rule: the members of a type parameter.* `T.E` is a type of its own, of which
the bounds of all the traits of `T` are known and nothing else. `T.k` is a
value that is not known, equal to itself only. When a trait gives the member a
value and no type, as in `comptime k = 5` or `comptime E = Int`, the member is
that value in generic code. A default `comptime k: Int = 5` does not make it
known. To name a member that two traits declare with different types is
`duplicate`.
:::

:::readable MojoGrimoire.Comptime.hiddenBounds
*Rule: what a method of a trait gives.* A method of the trait `P` with the
result `Self.E` gives an `E` as `P` declares it. When only another trait of the
type parameter asks that `E` is `Writable`, `print(x.f())` is `notPrintable`, and
to pass `x.f()` for a parameter of the type `Y: Writable` is `typeMismatch`.
:::

```pins
MojoGrimoire.Comptime.boundedType 14125065862314160906

MojoGrimoire.Comptime.Offered 14389334942349401103

MojoGrimoire.Comptime.ownedType 4537321205611033968

MojoGrimoire.Comptime.Offered.agree 7295274252939806554

MojoGrimoire.Comptime.writeBounds 507322872695298498

MojoGrimoire.Comptime.declareBounded 3004487657360063943

MojoGrimoire.Comptime.askedCall 17629412930191774592

MojoGrimoire.Comptime.promised 10592825677468268489

MojoGrimoire.Comptime.askedFamily? 11088991785985159951

MojoGrimoire.Comptime.askedValue 5287265846492966718

MojoGrimoire.Comptime.hiddenBounds 1367537176860328419
```
