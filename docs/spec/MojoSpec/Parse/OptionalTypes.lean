import VersoManual
import MojoGrimoire.Parse.OptionalTypes
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The members of optional values" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.heldIn MojoGrimoire.Parse.heldValue MojoGrimoire.Parse.construction MojoGrimoire.Parse.holding MojoGrimoire.Parse.emptiesAfter MojoGrimoire.Parse.emptyAfter MojoGrimoire.Parse.emptyFrom MojoGrimoire.Parse.holds
*Definition: full and empty.* An optional value is full when its list has an
element, and empty when it has none. One that holds the number of a file is empty too when the number is -1 (`nicheOf?`). Where the empty one comes from a call that gives `None` or a
`NoneType`, the call runs first.
:::

:::readable MojoGrimoire.Parse.heldSlotsIn MojoGrimoire.Parse.slotsOf MojoGrimoire.Parse.holderTy
*Definition: the origin parameters of the type.* A type of optional values or of tuples that hold pointers has
an origin parameter for each origin in what they hold (`holdingTy`), that of a pointer before those of the value
that it points to, and `self` in its
methods has the type with these parameters. No program can write their names.
:::

:::readable MojoGrimoire.Parse.wrapped MojoGrimoire.Parse.isDictLiteral MojoGrimoire.Parse.bracedElems? MojoGrimoire.Parse.braced
*Rule: becoming optional.* Where an `Optional[T]` is expected, `None` and a value of `NoneType` are the
empty one, a value of the type $`T` gives one that holds it, and an
`Optional[T]` stays what it is. Nothing else fits. The type of the value is the one it has
with nothing expected of it, so `3` is an `Int` and fits no
`Optional[Float64]`. A list literal without a type fits no initializer, and a
dictionary literal fits none of an optional dictionary. Braces hold the arguments of
the initializer: `{3}` is an `Optional[Int]` that holds `3`, and `{1, 2}` fits
none. Where
the type has an origin parameter of the function that is called, such as `Optional[Pointer[Int, _]]`, the
value says what it is.
:::

:::readable MojoGrimoire.Parse.optionalMembers
*Rule: the members.* `o.value()` and `o.unsafe_value()` return a reference to
what $`o` holds, and `o.take()` and `o.unsafe_take()` move it out, so that $`o` is empty
afterwards. All four fail when $`o` is empty. Of an `Optional` that is empty because the number of a file is -1, the two
unsafe ones give that number instead. `o[]` gives the same reference
as `o.value()`, but raises an `EmptyOptionalError[T]`. A condition on $`o`
holds when $`o` is full, whatever it holds. `o.or_else(d)` takes $`o` and
$`d` as `var` parameters do, and gives what $`o` holds, which moves once, or $`d` when it is empty.
`o^.deinit_with(f)` takes $`o` and calls `f` with what it holds, if anything, without a move.
:::

:::readable MojoGrimoire.Parse.optionalEquality MojoGrimoire.Parse.optionalWriter
*Rule: comparing and writing.* Two empty optional values are equal, an empty
and a full one are not, and two full ones are equal when what they hold is.
A full one is written as what it holds, and an empty one as `None`.
:::

:::readable MojoGrimoire.Parse.optionalDecl
*Definition: the declaration of `Optional[T]`.* It has the members above. It
is copied, moved and destroyed as a $`T` is, compares when a $`T` does, can
be written when a $`T` can, and is `RegisterPassable` when $`T` is. It has `or_else`, which destroys one of two values,
when a $`T` can be destroyed.
A trait that only an extension gives $`T` does not count for this.
Whatever it holds, it is `Boolable`, `Defaultable` and `Iterable`.
:::

```pins
MojoGrimoire.Parse.heldIn 18026713840100645213

MojoGrimoire.Parse.heldValue 8964499353364526440

MojoGrimoire.Parse.holding 3862683576097442548

MojoGrimoire.Parse.holds 6350400302334451138

MojoGrimoire.Parse.wrapped 11137673368220960503

MojoGrimoire.Parse.optionalMembers 11384985462749274234

MojoGrimoire.Parse.optionalEquality 13603067498667436125

MojoGrimoire.Parse.optionalWriter 9137815518165752812

MojoGrimoire.Parse.optionalDecl 4885447430526455872

MojoGrimoire.Parse.construction 3532579878215618995

MojoGrimoire.Parse.heldSlotsIn 11767057332575443881

MojoGrimoire.Parse.slotsOf 8394004235556453339

MojoGrimoire.Parse.holderTy 10748918455228987052

MojoGrimoire.Parse.emptyAfter 16536776555461087496

MojoGrimoire.Parse.emptyFrom 17375553228726677543

MojoGrimoire.Parse.emptiesAfter 12477404779268702990

MojoGrimoire.Parse.isDictLiteral 6773927574495433379

MojoGrimoire.Parse.bracedElems? 1545001319487885848

MojoGrimoire.Parse.braced 5277135139665181794
```
