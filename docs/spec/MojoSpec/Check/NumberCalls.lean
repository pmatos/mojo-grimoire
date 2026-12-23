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
there are functions that give a whole number near a value, the digits of an
integer, and a power by a modulus, or say whether there is such a power. They
read arguments of that one type. No program can name them: the functions of
the standard library's prelude are written with them.
:::

:::readable MojoGrimoire.Check.unfitSig
*Rule: a call that does not fit a function with one declaration.* `abs`,
`divmod`, `swap` and `hash` have one declaration each, for every type that has
what it needs. A call with another number of arguments is an `arityMismatch`,
and a value of another type a `typeMismatch`. The arguments of `swap` must
also be places that can change, or the call is an `immutablePlace`.
:::

```pins

MojoGrimoire.Check.numberCallee 16072549106416828148

MojoGrimoire.Check.numberCall? 7108702774462610389

MojoGrimoire.Check.numberFunctions 4977070476450994174

MojoGrimoire.Check.numberSig 11424770214666080721

MojoGrimoire.Check.unfitSig 1322608128160562818
```
