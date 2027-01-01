import VersoManual
import MojoGrimoire.Parse.VariantTypes
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Declaring the types of variants" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.textLines MojoGrimoire.Parse.variantSource
*Definition: the members of `Variant[T₀, …, Tₙ]`.* For each type $`T_k` it has

- an `@implicit` initializer that takes a value of $`T_k` as `var`, so that such
  a value converts to the variant where one is expected;
- an initializer with the keyword parameter `init_with`, a function whose result goes in without a move, and a
  `set` with the same parameter;
- `isa`, which tells whether it holds one;
- `set`, which first destroys the value that it holds and then moves the new
  one in;
- `unwrap`, which consumes the variant and moves its value out;
- `deinit_with`, which consumes the variant and gives its value to a function that
  ends it, or that only reads it, after which it dies;
- `replace` for each other type and for $`T_k` itself, which moves the old value
  out before it moves the new one in.

`unwrap`, `deinit_with` and `replace` stop the program when the variant holds a value of another
type, before that value dies. A variant with a type that is not `Deinitable` is not so either, and has no
`set`. Of a type parameter whose bounds do not say that it is `Movable`, only `isa` is there. A type that is listed twice counts at its first place.
:::

:::readable MojoGrimoire.Parse.equalVariantSource MojoGrimoire.Parse.writtenVariantSource
*Definition: comparing and writing.* Two variants are equal when they hold
values of the same type, by its place in the list, and these are equal. A
variant is written as the value that it holds is, with nothing around it.
:::

:::readable MojoGrimoire.Parse.variantDecl
*Rule: what a variant can do.* A variant is copied implicitly when a value
of each of its types is, explicitly when a value of each can be copied at
all, and otherwise not. It can be compared for equality, written or hashed
when a value of each of its types can. A value of `NoneType` can be written, but
not compared or hashed. A struct that has such a trait only from an extension does not count.
:::

```pins
MojoGrimoire.Parse.textLines 16415654370613544172

MojoGrimoire.Parse.variantSource 1637096843492857090

MojoGrimoire.Parse.equalVariantSource 949070270077386563

MojoGrimoire.Parse.writtenVariantSource 14631479000730416790

MojoGrimoire.Parse.variantDecl 14852910330299341961
```
