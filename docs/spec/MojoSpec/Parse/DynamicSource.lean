import VersoManual
import MojoGrimoire.Parse.DynamicSource
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Libraries opened while a program runs: readable blocks" =>

:::moduleDocs
:::

`OwnedDLHandle` of `std.ffi` is an open library. Its functions are those of C.

:::readable MojoGrimoire.Parse.handleTypeSource MojoGrimoire.Parse.lookupSource MojoGrimoire.Parse.symbolSource
*Rule: a handle.* `OwnedDLHandle(path)` opens the library that a text or any other value of the trait
`PathLike` names, and `OwnedDLHandle()` the program itself. Both raise an `Error` when there is none
(`System.openLibrary`). A handle can move and has no copy. The library is closed when the handle dies.

```
from std.ffi import OwnedDLHandle

def main() raises:
    var h = OwnedDLHandle("libm.so.6")
    print(h.call["floor", Float64](2.5))
    var f = h.get_function[Float64]("ceil")
    print(f(2.5), h.check_symbol("nosuch"))
```

This prints `2.0` and `3.0 False`.

- `h.check_symbol(x)` tells whether the library has the name `x`.
- `h.call["x", R](args)` calls the function `x`, for a result of the type `R`, or `NoneType` when it is left out. It passes
  the arguments as `external_call` does. A name that is not there ends the program at once: no
  destructor runs, and no handler takes it.
- `h.get_function[R](x)` gives a value that is called as the function is. It raises an `Error` when the
  name is not there. The value names the handle as its origin, so it keeps the handle alive, and it cannot
  be used once the handle has moved. `R` is no type of functions with the conventions of C, which is `violatedConstraint`.
- `h.get_symbol[T](x)` gives an optional pointer to the data `x`, which can change it when `h` can change. The
  name may also be a text for C, `cstr_name=`.
- `h.borrow()` gives a handle that copies and does not keep `h` alive. Its `get_function` takes the type
  of the whole function, such as `def(Float64) thin abi("C") -> Float64`, and ends the program when the
  name is not there.
- `OwnedDLHandle(unsafe_uninitialized=True)` opens nothing, and is `False` as a condition.
:::

:::readable MojoGrimoire.Parse.dynamicSource
*Definition: the flags.* The members of `RTLD` are the flags of an opening, and can be joined by `|`.
`default_rtld` is `RTLD.NOW | RTLD.GLOBAL`.
:::

```pins
MojoGrimoire.Parse.handleTypeSource 2184863575441607949

MojoGrimoire.Parse.lookupSource 6538099606994285616

MojoGrimoire.Parse.symbolSource 15459723253715294895

MojoGrimoire.Parse.dynamicSource 15224019494944034922
```
