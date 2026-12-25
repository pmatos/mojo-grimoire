import VersoManual
import MojoGrimoire.Check.MathTypes
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Types of the functions of numbers" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.MathParam MojoGrimoire.Check.MathResult MojoGrimoire.Check.pairTy MojoGrimoire.Check.mathShape? MojoGrimoire.Check.mathTypes?
*Rule: what a function of numbers takes and gives.* Let $`v` be the type of the
first argument, a number type or a type of vectors.

- `sqrt`, `floor`, `ceil`, `trunc`, `exp`, `log`, `sin` and `cos` take one value
  of the type $`v` and give one. So do the functions of `std.bit`, and a turn
  of the bits takes a count too, an $`\mathsf{Int}` in brackets.
- `copysign`, `nextafter`, `remainder`, `ceildiv`, `align_up` and `align_down` take two, and
  `fma` and `clamp` three.
- `isnan`, `isinf`, `isfinite` and `isclose` give a $`\mathsf{Bool}` for
  numbers, and for vectors a mask. The tolerances of `isclose` are of the type
  $`\mathsf{Float64}` for both.
- `modf` and `frexp` give a tuple of two values of the type $`v`.
- `ldexp` takes an exponent for each lane, of the type $`\mathsf{Int32}`.
- `round(x, n)` takes one $`\mathsf{Int}` for all lanes.
:::

:::readable MojoGrimoire.Check.mathOnVectors
*Rule: the functions that take vectors.* These are all functions of the rule
above but `log2_ceil`. Neither `gcd`, `lcm`, `factorial`, `comb` nor `perm`
takes a vector.
:::

:::readable MojoGrimoire.Check.mathTakes MojoGrimoire.Check.mathConstrains
*Rule: the numbers that a function is defined on.*

- `sqrt`, `floor`, `ceil`, `trunc`, `clamp`, `isnan`, `isinf` and `isfinite` are
  defined on all numbers and on boolean scalars.
- `copysign`, `ceildiv`, `fma`, `modf` and `round` with a number of digits are
  defined on integers and floating-point numbers.
- `nextafter` is defined on numbers of the types $`\mathsf{Float32}` and
  $`\mathsf{Float64}`.
- `align_up`, `align_down` and the functions of `std.bit` are defined on
  integers, and all others on floating-point numbers.

`copysign`, `nextafter`, `ceildiv`, `fma`, `modf`, `round`, `isclose` and the
functions of `std.bit` state this as a constraint, which is judged where the call is
instantiated: a call with other numbers is then `violatedConstraint`, after
every error in the types.
:::

```pins
MojoGrimoire.Check.MathParam 7427176304015683646

MojoGrimoire.Check.MathResult 4803421587499421382

MojoGrimoire.Check.pairTy 18338645395995530328

MojoGrimoire.Check.mathShape? 9501910467141607493

MojoGrimoire.Check.mathTypes? 11745966145446187184

MojoGrimoire.Check.mathOnVectors 5669254966770071311

MojoGrimoire.Check.mathTakes 7360251789345885045

MojoGrimoire.Check.mathConstrains 17445969925074651286
```
