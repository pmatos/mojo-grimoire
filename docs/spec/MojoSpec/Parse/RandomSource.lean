import VersoManual
import MojoGrimoire.Parse.RandomSource
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Random numbers of the library: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.seedSource MojoGrimoire.Parse.belowSource MojoGrimoire.Parse.drawSource
*Rule: `seed` and single numbers.* `seed(a)` makes `a` the key of the shared
generator, and starts it again. `seed()` takes a key from the clock, and this
specification does not say which one a time gives. `random_ui64(a, b)` and `random_si64(a, b)` give an integer from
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

:::readable MojoGrimoire.Parse.randintSource MojoGrimoire.Parse.randSource MojoGrimoire.Parse.scaledSource MojoGrimoire.Parse.boundSource MojoGrimoire.Parse.fillSource
*Rule: filling.* `randint(xs, a, b)` and `rand(xs)` give each element of a list,
an array or a view that can change a number of its own, from the first on. With a
pointer `p` and a size $`n`, `randint(p, n, a, b)` and `rand(p, n)` fill the $`n` numbers
behind it. The elements may be numbers of any type, for `randint` of any integer type:
the draw is an integer of 64 bits, of which a shorter type keeps the low bits.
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

:::readable MojoGrimoire.Parse.normalSource MojoGrimoire.Parse.randomNumberCalls
*Rule: `randn_float64` and `randn`.* A normally distributed number with the mean
$`m` and the standard deviation $`d` is made of two draws $`u` and $`v` of
`random_float64()`, each step in `Float64`:
$$`m + d \sqrt{-2 \ln u}\,\cos(2 \pi v)`
`randn(xs, m, d)` gives each element of `xs` such a number, converted to its type. The
last digit of some cosines is open. The number has a meaning when it is the same for
the numbers next to that cosine too, as it mostly is after the conversion to a
shorter type.
:::

:::readable MojoGrimoire.Parse.normalGeneratorSource
*Rule: `NormalRandom`.* A generator with the arguments of a `Random` gives normally
distributed numbers in `Float32`, of which every digit is known.

- `step_normal(m, d)` takes two steps with the values $`a` and $`b` of
  `step_uniform()`. With $`u = 1 - a_i`, $`v = 1 - b_i` and $`r = \sqrt{-2 \ln u}`, the
  lane $`i` of the eight is $`r \cos(2 \pi v)\,d + m`, and the lane $`i + 4` is
  $`r \sin(2 \pi v)\,d + m`.
- `step_normal_4(m, d)` takes one step with the four words $`w`, as numbers in
  `Float32`. Two of them give two lanes. With $`u = 2^{-32} w_i + 2^{-33}`, $`r` as
  above and the angle $`t = 2 \pi (2^{-32} w_{i+1} + 2^{-33})`, each rounded once, the
  lane $`i`, 0 or 2, is $`r \sin(t)\,d + m` and the next one $`r \cos(t)\,d + m`.
:::

:::readable MojoGrimoire.Parse.randomSource
*Definition: the declarations of `std.random`.* A file has the declarations of
the names that it imports.
:::

```pins
MojoGrimoire.Parse.belowSource 6860984127989762666

MojoGrimoire.Parse.seedSource 11252149128983398445

MojoGrimoire.Parse.drawSource 12811012632324823636

MojoGrimoire.Parse.randintSource 10255744571155504461

MojoGrimoire.Parse.randSource 15886196776328327297

MojoGrimoire.Parse.scaledSource 4273288357003595189

MojoGrimoire.Parse.boundSource 5935140904544382106

MojoGrimoire.Parse.shuffleSource 14998826857923129632

MojoGrimoire.Parse.generatorSource 14593078756872912918

MojoGrimoire.Parse.randomSource 4138026938948899210

MojoGrimoire.Parse.fillSource 16336359043951395687

MojoGrimoire.Parse.normalSource 15542027012064837280

MojoGrimoire.Parse.randomNumberCalls 11670367188514877780

MojoGrimoire.Parse.normalGeneratorSource 1019635251112057116
```
