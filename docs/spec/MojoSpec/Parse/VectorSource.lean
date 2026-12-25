import VersoManual
import MojoGrimoire.Parse.VectorSource
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The functions of numbers on vectors" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.lanewiseSource MojoGrimoire.Parse.vectorSourceOf
*Rule: a function of numbers on vectors.* The lane $`i` of the result is what
the function gives for the lanes $`i` of its arguments, each a number:

$$`f(x, y)_i = f(x_i, y_i).`

An argument that is a number for vectors too, such as the digits of `round`, is
the same for every lane. A function that gives a pair of numbers gives a pair of
vectors, the first of which holds the first part for each lane. All arguments
are evaluated, once each, before the first lane is computed.
:::

```pins
MojoGrimoire.Parse.lanewiseSource 14099512354483971612

MojoGrimoire.Parse.vectorSourceOf 17498359959305579323
```
