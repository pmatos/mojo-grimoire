import VersoManual
import MojoGrimoire.Check.NumberCalls
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Signatures of the functions of numbers" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.numberCallee MojoGrimoire.Check.numberCall? MojoGrimoire.Check.numberFunctions MojoGrimoire.Check.numberSig MojoGrimoire.Check.codepointSig
*Definition: the hidden functions of numbers.* For each type of numbers
there are functions that give a whole number near a value, the number of the type that
follows it on the way to another, a square root, the
parts of a number, a product and a sum rounded once, a number times a power of
two, an exponential, a logarithm, a sine and a cosine, the digits of an integer, a power by a modulus, and the text of the
codepoint with a number, or say whether there is such a power, such a
codepoint or a known sine. Others count, reverse or turn the bits of an integer. They read
arguments of that one type, but the exponent of a power of two is an `Int32`,
and the places of a turn are an `Int`. One more ends the program with an
integer as its code. Three mark the start and the end of an operation on an atomic
value, and a fence, and give nothing. No program can name them: the functions of the
standard library are written with them.
:::

:::readable MojoGrimoire.Check.indexMark MojoGrimoire.Check.indexFunction?
*Definition: operations on indices.* Each operation of inline MLIR on indices is a function of numbers, which
takes the `Int` of each index and gives an `Int`.
:::

:::readable MojoGrimoire.Check.unfitSig
*Rule: a call that does not fit a function with one declaration.* `abs`,
`divmod`, `swap`, `hash` and `deinit` have one declaration each, for every type that has
what it needs, `chr` has one that takes an `Int`, and `dealloc` one that takes an
`Allocation`. So have `count` and
`repeat` of `std.itertools`, for two numbers and for a value that can be copied
with the number of copies. A call with another number of arguments is an
`arityMismatch`, and a value of another type a `typeMismatch`. The arguments of `swap` must
also be places that can change, or the call is an `immutablePlace`.
:::

:::readable MojoGrimoire.Check.misfitMark MojoGrimoire.Check.mathSig MojoGrimoire.Check.mathSig.numbers MojoGrimoire.Check.mathSig.number MojoGrimoire.Check.mathSig.closeness
*Rule: a call that does not fit an imported function.* The functions of
`std.math`, `std.testing`, `std.bit`, `std.os`, `std.time` and `std.memory` that have one
declaration follow the same rule:
`arityMismatch` for the number of arguments, and `typeMismatch` for a value of
another type. A turn of bits with no count in brackets is an `arityMismatch`
too. `ceildiv`, `gcd`, `lcm` and `assert_equal`
have several declarations, and a call that fits none is `noMatchingInit`. `write_to`, `write_repr_to` and
`__hash__` of a value of the library take one argument, which they may change.
:::

:::readable MojoGrimoire.Check.unmetMark MojoGrimoire.Check.unprovenMark MojoGrimoire.Check.numbersOfKind MojoGrimoire.Check.unmetError?
*Rule: numbers of the wrong kind.* `remainder`, `frexp`, `ldexp`, `log`, `sin` and `cos` need
floating-point numbers, and `align_up`, `align_down` and the functions of
`std.bit` integers. A call of one
of them with numbers of the other kind is a `violatedConstraint`. `exp` of an integer
is `noMatchingInit`. A condition that nothing at the call proves is `unprovenConstraint`.
:::

```pins
MojoGrimoire.Check.numberCallee 2653215002268210483

MojoGrimoire.Check.numberCall? 1854314311127504161

MojoGrimoire.Check.numberFunctions 9353012716554911700

MojoGrimoire.Check.numberSig 13193060437117762014

MojoGrimoire.Check.unfitSig 616158596801188120

MojoGrimoire.Check.misfitMark 5488981634482292132

MojoGrimoire.Check.mathSig 16171315844264076707

MojoGrimoire.Check.mathSig.numbers 4675443869965080331

MojoGrimoire.Check.unmetMark 17589033570321219970

MojoGrimoire.Check.numbersOfKind 13859669829704451857

MojoGrimoire.Check.unmetError? 9589703939357502452

MojoGrimoire.Check.mathSig.number 17023348537823621228

MojoGrimoire.Check.mathSig.closeness 5109825852001230058

MojoGrimoire.Check.codepointSig 15826896385169256377

MojoGrimoire.Check.unprovenMark 13614468901741665228

MojoGrimoire.Check.indexMark 5483156168869914491

MojoGrimoire.Check.indexFunction? 17347118291320864752
```
