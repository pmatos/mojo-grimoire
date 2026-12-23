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
there are functions that give a whole number near a value, the digits of an
integer, a power by a modulus, or the text of the codepoint with a number, or
say whether there is such a power or such a codepoint. They
read arguments of that one type. No program can name them: the functions of
the standard library's prelude are written with them.
:::

:::readable MojoGrimoire.Check.unfitSig
*Rule: a call that does not fit a function with one declaration.* `abs`,
`divmod`, `swap` and `hash` have one declaration each, for every type that has
what it needs, and `chr` has one that takes an `Int`. A call with another number of arguments is an `arityMismatch`,
and a value of another type a `typeMismatch`. The arguments of `swap` must
also be places that can change, or the call is an `immutablePlace`.
:::

```pins

MojoGrimoire.Check.numberCallee 2653215002268210483

MojoGrimoire.Check.numberCall? 1854314311127504161

MojoGrimoire.Check.numberFunctions 3424393262983782659

MojoGrimoire.Check.numberSig 8712730512919062744

MojoGrimoire.Check.unfitSig 7742714319159025982

MojoGrimoire.Check.codepointSig 11726289668495644609
```
