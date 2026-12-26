import VersoManual
import MojoGrimoire.Check.PointerParameters
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Arguments by name for the methods of a pointer" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.pointerParameters
*Rule: the names of a pointer's parameters.* A call of a method of a pointer binds its arguments to these
parameters as a call of any other function does. For a pointer `p` to a number:

- `p.unsafe_load(offset=1)`, `p.unsafe_store(val=7, offset=1)` and `p.__add__(offset=2)` are calls;
- `p.unsafe_offset(offset=1)`, `p.unsafe_write(value=3)` and `p.__eq__(rhs=p)` are `noMatchingMethod`, because the
  parameter of each takes no name;
- `p.unsafe_take_pointee(at=1)` is `unexpectedKeyword`, since the method has one form and no parameter.
:::

```pins
MojoGrimoire.Check.pointerParameters 3410636915271544786
```
