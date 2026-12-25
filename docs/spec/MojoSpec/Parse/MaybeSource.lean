import VersoManual
import MojoGrimoire.Parse.MaybeSource
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Places without a value" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.maybeSource
*Rule: what every such place has.* `MaybeUninit[T]()` is a place with no value, and `MaybeUninit(v)` one into which `v`
moves.

- `m.unsafe_write(v)` moves `v` to the place. It destroys nothing, so a value that was there is lost.
- `m.unsafe_assume_init()` is the place of the value, which can be changed where `m` can. `m^.unsafe_assume_init()`
  moves the value out, and the place ends.
- `m.unsafe_ptr()` is a pointer to the value.
- `m^.unsafe_deinit()` destroys the value and ends the place. `m^.unsafe_forget()` ends it and destroys nothing.

A read of a place without a value stops the program with an error of the model, as any read of memory without a value does.
:::

:::readable MojoGrimoire.Parse.zeroedMaybeSource
*Rule: zero bytes.* `MaybeUninit[T].zeroed()` is a place with a value all of whose bytes are 0, such as the number 0 or
`False`.
:::

:::readable MojoGrimoire.Parse.lostMaybeSource MojoGrimoire.Parse.copiedMaybeSource MojoGrimoire.Parse.maybeDecl
*Rule: what depends on the type.* The place never destroys its value at its own end. So only when the destruction of a
$`T` does nothing may a place end like any other value, and only then does `m.write(v)` exist, which is `unsafe_write` by
another name. For any other $`T` a place that ends without a call is `missingExplicitDestruction`, and `write` is
`violatedConstraint`.

`m.copy()` copies the bytes of the place, whether a value is there or not. It exists only when a copy of a $`T` is one of its
bytes, and is `violatedConstraint` otherwise. No place is copied without a call. In the same way a place can be moved
only when a move of a $`T` is one of its bytes. For any other $`T` a transfer of the place to a variable is `notMovable`.
:::

```pins

MojoGrimoire.Parse.maybeSource 12058942424361028117

MojoGrimoire.Parse.zeroedMaybeSource 13021563141592390700

MojoGrimoire.Parse.lostMaybeSource 5188215865171903578

MojoGrimoire.Parse.copiedMaybeSource 14320175039659668691

MojoGrimoire.Parse.maybeDecl 1682549638155758990
```
