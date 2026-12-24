import VersoManual
import MojoGrimoire.Parse.RandomSource
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Random numbers of the library: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.seedSource MojoGrimoire.Parse.drawSource
*Rule: `seed` and single numbers.* `seed(a)` makes `a` the key of the shared
generator, and starts it again. `seed()` takes the key from the clock, which has
no meaning here. `random_ui64(a, b)` and `random_si64(a, b)` give an integer from
$`a` to $`b`, both included, and $`a` without a draw when it is not below
$`b`. `random_float64(a, b)` gives $`a + u (b - a)` with a $`u` from 0 up to 1,
a multiple of $`2^{-53}`:

```
from std.random import random_ui64, seed

def main():
    seed(1)
    print(random_ui64(1, 6), random_ui64(1, 6))
```

This prints `5 4`, in every run.
:::

:::readable MojoGrimoire.Parse.randintSource MojoGrimoire.Parse.randSource MojoGrimoire.Parse.scaledSource MojoGrimoire.Parse.boundSource MojoGrimoire.Parse.filledTypes
*Rule: filling.* `randint(xs, a, b)` and `rand(xs)` give each element of a list,
an array or a view that can change a number of its own, from the first on.
`rand` gives floating-point elements a number from `min` to `max`, 0 and 1 when
they are left out. With an `int_scale` of $`s` that number is rounded down to a
multiple of $`2^{-s}`. An integer element gets an integer from `min` to `max`,
without their fractions. A bound that a `UInt64` or an `Int64` cannot hold has no
meaning here.
:::

:::readable MojoGrimoire.Parse.shuffleSource
*Rule: `shuffle`.* The elements of a list change places. Each one, from the
last to the second, is swapped with one that stands before it or with itself.
:::

:::readable MojoGrimoire.Parse.generatorSource
*Rule: `Random`.* A generator of the program's own holds its key and its counter.
`step()` gives the block of the counter, as a vector, and adds 1 to it.
`step_uniform()` and `step_uniform_unbiased()` make four numbers between 0 and 1
of a step.
:::

:::readable MojoGrimoire.Parse.randomSource MojoGrimoire.Parse.randomSource.normal
*Definition: the declarations of `std.random`.* A file has the declarations of
the names that it imports. A normally distributed number is made with a logarithm
and a cosine, whose last digits this semantics does not give, so `randn` and
`randn_float64` have no meaning here.
:::

```pins
MojoGrimoire.Parse.seedSource 13378236195129411520

MojoGrimoire.Parse.drawSource 2959855161824626204

MojoGrimoire.Parse.randintSource 15843425757722215838

MojoGrimoire.Parse.randSource 1697724989234096594

MojoGrimoire.Parse.scaledSource 4273288357003595189

MojoGrimoire.Parse.boundSource 5935140904544382106

MojoGrimoire.Parse.filledTypes 1001438587738467585

MojoGrimoire.Parse.shuffleSource 14998826857923129632

MojoGrimoire.Parse.generatorSource 14593078756872912918

MojoGrimoire.Parse.randomSource 7624062744542259996

MojoGrimoire.Parse.randomSource.normal 7609988030675994491
```
