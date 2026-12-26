import VersoManual
import MojoGrimoire.Parse.VectorTypes
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Declarations of vector types" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.vectorSource MojoGrimoire.Parse.vectorDecl
*Definition: the members of a vector type.* A vector is copied implicitly and
trivially. It has a getter and a setter of its lanes at an $`\mathsf{Int}`, so
a lane is a value behind a subscript and no place of its own. `len` gives the
number of lanes. A vector is true when some lane is not zero. `==` holds when
all lanes are equal, and `!=` when some differ. It has a hash. It is
written as its lanes between square brackets, separated by a comma and a space, each of
these a piece.
:::

:::readable MojoGrimoire.Parse.vectorStructs
*Definition: the vector types of a program.* A program declares each type of
vectors that it writes, and those that its operations take and give, with the
tuples of two of them.
:::

```pins
MojoGrimoire.Parse.vectorSource 9421491249553882614

MojoGrimoire.Parse.vectorDecl 10178842660583846192

MojoGrimoire.Parse.vectorStructs 8822049219709361312
```
