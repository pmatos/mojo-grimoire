import VersoManual
import MojoGrimoire.Parse.DictKeys
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Dictionaries from keys" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.iteratedType?
*Definition: what keys may come from.* The elements of a list, an array, a dictionary, a
set or a deque, and the numbers of a range.
:::

:::readable MojoGrimoire.Parse.TyEnv.keysListed?
*Rule: keys that an iterator gives.* An iterator, or an optional value, first becomes the
list of what it gives. An iterator in a variable is copied and stays where it is. The
rule leaves out elements of a struct whose copies or moves the program can see.
:::

:::readable MojoGrimoire.Parse.TyEnv.fromKeys?
*Rule: `Dict[K, V].fromkeys(xs, v)`.* It stores a copy of $`v` for each element of $`xs`
in order. The elements must be of the type $`K` itself, and $`v` becomes a $`V` as
an argument does. Both types must be ones that can be copied. $`xs` and $`v` are both
needed. `Dict.fromkeys(xs, v)` takes the types from the elements and from $`v`, and
`d.fromkeys(xs, v)` those of $`d`, which it does not read. Any other call is
`noMatchingMethod`.
:::

```pins
MojoGrimoire.Parse.iteratedType? 15999881304326025009

MojoGrimoire.Parse.TyEnv.fromKeys? 8079458378390257049

MojoGrimoire.Parse.TyEnv.keysListed? 8946581840748434167
```
