import VersoManual
import MojoGrimoire.Comptime.PackValues
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "All the arguments as one value: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.packValueName MojoGrimoire.Comptime.mutePackName MojoGrimoire.Comptime.packValueSource MojoGrimoire.Comptime.withPackValues MojoGrimoire.Comptime.packValue MojoGrimoire.Comptime.packArgs
*Rule: a pack given on as one value.* In a function with `*args: *Ts`, `args` alone may be an argument
for a parameter whose type is a type parameter:

```
def show[T: Writable](x: T):
    print(x)

def all[*Ts: Writable](*args: *Ts):
    show(args)
```

`all(1, "a")` prints `(1, a)`. The value can be written if each argument can. It is no `ImplicitlyCopyable`
type, so a `var` parameter does not take `args`. With `var *args: *Ts` it takes `args^`, and in a function that does not
own its arguments that is `transferFromBorrowed`.

*Note.* Arguments of types of the program have no meaning here when they write themselves or are moved.
:::

```pins
MojoGrimoire.Comptime.packValueName 2628137417070277941

MojoGrimoire.Comptime.mutePackName 13863835960168570280

MojoGrimoire.Comptime.packValueSource 710592006045760757

MojoGrimoire.Comptime.withPackValues 3412189341412219197

MojoGrimoire.Comptime.packValue 10886799937419733890

MojoGrimoire.Comptime.packArgs 392851966336908550
```
