import VersoManual
import MojoGrimoire.Check.NumberCalls
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Signatures of the functions of numbers" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.numberCallee MojoGrimoire.Check.numberCall? MojoGrimoire.Check.numberFunctions MojoGrimoire.Check.numberSig
*Definition: the hidden functions of numbers.* For each type of numbers
there are functions that give a whole number near a value, a square root, the
parts of a number, a product and a sum rounded once, a number times a power of
two, the digits of an integer, and a power by a modulus, or say whether there
is such a power. They read arguments of that one type, and the exponent of a
power of two is an `Int32`. No program can name them: the functions of the
standard library are written with them.
:::

:::readable MojoGrimoire.Check.unfitSig
*Rule: a call that does not fit a function with one declaration.* `abs`,
`divmod`, `swap` and `hash` have one declaration each, for every type that has
what it needs. A call with another number of arguments is an `arityMismatch`,
and a value of another type a `typeMismatch`. The arguments of `swap` must
also be places that can change, or the call is an `immutablePlace`.
:::

:::readable MojoGrimoire.Check.misfitMark MojoGrimoire.Check.mathSig MojoGrimoire.Check.mathSig.numbers MojoGrimoire.Check.mathSig.number MojoGrimoire.Check.mathSig.closeness
*Rule: a call that does not fit an imported function.* The functions of
`std.math` and `std.testing` that have one declaration follow the same rule:
`arityMismatch` for the number of arguments, and `typeMismatch` for a value of
another type. `ceildiv`, `gcd`, `lcm`, `assert_equal` and `assert_not_equal`
have several declarations, and a call that fits none is `noMatchingInit`.
:::

:::readable MojoGrimoire.Check.unmetMark MojoGrimoire.Check.numbersOfKind MojoGrimoire.Check.unmetError?
*Rule: numbers of the wrong kind.* `remainder`, `frexp` and `ldexp` need
floating-point numbers, and `align_up` and `align_down` integers. A call of one
of them with numbers of the other kind is a `violatedConstraint`.
:::

```pins

MojoGrimoire.Check.numberCallee 16072549106416828148

MojoGrimoire.Check.numberCall? 7108702774462610389

MojoGrimoire.Check.numberFunctions 12571694320431870596

MojoGrimoire.Check.numberSig 6125031506374103413

MojoGrimoire.Check.unfitSig 140170007900709481

MojoGrimoire.Check.misfitMark 8488053270896045759

MojoGrimoire.Check.mathSig 1629312509719451917

MojoGrimoire.Check.mathSig.numbers 2935545431884113380

MojoGrimoire.Check.unmetMark 5383937547398869304

MojoGrimoire.Check.numbersOfKind 4951804099332246906

MojoGrimoire.Check.unmetError? 5797665934345541504

MojoGrimoire.Check.mathSig.number 12550538924280255221

MojoGrimoire.Check.mathSig.closeness 10778308308740777692
```
