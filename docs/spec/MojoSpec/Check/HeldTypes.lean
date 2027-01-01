import VersoManual
import MojoGrimoire.Check.HeldTypes
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "What a type holds and the origins in it" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.originsIn
*Definition: the origins that a type brings.* The type of a pointer, of a view or of a
struct that holds one names the places that it may point into. A list or an
array of such values brings the origins of its elements.
:::

:::readable MojoGrimoire.Check.broughtOrigin MojoGrimoire.Check.closedTy
*Definition: a type with parameters for its origins.* `Pointer[Int, origin_of(a)]` becomes
`Pointer[Int, o]` with an origin parameter $`o`, and a type with two origins gets two parameters. A
pointer to memory that no variable holds stays as it is.
:::

:::readable MojoGrimoire.Check.heldSlot MojoGrimoire.Check.slotNumber? MojoGrimoire.Check.isHeldSlot MojoGrimoire.Check.closedTypes MojoGrimoire.Check.sameUse MojoGrimoire.Check.useNumber MojoGrimoire.Check.closedText MojoGrimoire.Check.withUses MojoGrimoire.Check.holdingTy MojoGrimoire.Check.tupleOf MojoGrimoire.Check.optionalOf
*Rule: the type of a tuple with pointers.* `(Pointer(to=a), 1)` has the type
`Tuple[Pointer[Int, origin_of(a)], Int]`, and it is used as a value of a struct with an origin
parameter that is given the origin of `a`:

```
struct Pair[o: Origin]:
    var first: Pointer[Int, Self.o]
    var second: Int
```

So `a` lives as long as any part of the tuple is used, even when only the second element is. A
move of `a` ends the tuple, and a later use of either element is an error. Two tuples whose pointers
have different origins are of different types: after `var t = (Pointer(to=a), 1)`, the
assignment `t = (Pointer(to=b), 1)` is rejected. `Optional[Pointer[Int, origin_of(a)]]` is a
type in the same way, and `None` fits each such type. The origin parameter of such a type has a name that no
program can write, so a struct of a program may have a parameter `held0` of its own.

The representation of such a value says of each view of a list in it whether the view may change what it shows:
`repr((xs[0:1], 1))` starts with `Tuple[Span[True, ` where `xs` may change, and with `Tuple[Span[False, ` where it is only read.
:::

:::readable MojoGrimoire.Check.broughtName MojoGrimoire.Check.isBrought
*Definition: an origin that a type argument brings.* A struct or a function with a type parameter `T` has an origin
parameter for each origin in the type that is given for `T`. Inside the declaration nothing more is known of it.
Its name is one that no program can write, so a parameter that a program names `T_origin0` is not such a one.
:::

:::readable MojoGrimoire.Check.openedTy
*Rule: the type of an element.* The element `t[0]` of the tuple above has the type
`Pointer[Int, origin_of(a)]`, and so has the variable `p` after `var p, n = t`. What `o.value()`,
`o.take()` and `o.or_else(q)` give for an optional value $`o` names its origins as well. A part that only reads what it shows, such as a view that
an iterator over a text gives, does so in every tuple and optional value.
:::

:::readable MojoGrimoire.Check.tupleTypes? MojoGrimoire.Check.heldTy?
*Definition: the types that a tuple and an optional value hold.* The types of the
elements of a tuple are those of the fields of its type's declaration. The type of
what an optional value holds is read from its declaration too. Each names the origins
that the type of the value gives.
:::

:::readable MojoGrimoire.Check.variantTypes?
*Definition: the types of a variant.* They are read from the declaration of its
type, which has a hidden list for each.
:::

```pins

MojoGrimoire.Check.slotNumber? 11526188493718772594

MojoGrimoire.Check.originsIn 11814412437169452879

MojoGrimoire.Check.broughtOrigin 9002202953568939743

MojoGrimoire.Check.closedTy 3978294599532988948

MojoGrimoire.Check.heldSlot 14530084684494732268

MojoGrimoire.Check.isHeldSlot 9077138036761391557

MojoGrimoire.Check.broughtName 4799081004120062774

MojoGrimoire.Check.isBrought 14210417790684296449

MojoGrimoire.Check.closedTypes 14791443892403569055

MojoGrimoire.Check.holdingTy 7825207814135362929

MojoGrimoire.Check.tupleOf 1285194120429891921

MojoGrimoire.Check.optionalOf 14875989876811454261

MojoGrimoire.Check.openedTy 15031268806061185431

MojoGrimoire.Check.tupleTypes? 4732159732248835067

MojoGrimoire.Check.heldTy? 4059339871497852316

MojoGrimoire.Check.variantTypes? 6001181936901989265

MojoGrimoire.Check.closedText 4154823157792137107

MojoGrimoire.Check.sameUse 13101414468026208852

MojoGrimoire.Check.useNumber 17007599884903221965

MojoGrimoire.Check.withUses 10494412354814683401
```
