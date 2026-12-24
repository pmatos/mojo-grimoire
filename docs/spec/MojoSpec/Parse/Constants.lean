import VersoManual
import MojoGrimoire.Parse.Constants
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The syntax of parameters and constants: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.ctParams MojoGrimoire.Parse.boundName MojoGrimoire.Parse.paramBound MojoGrimoire.Parse.markInferred MojoGrimoire.Parse.plainTypeParams? MojoGrimoire.Parse.ctClaims MojoGrimoire.Parse.addSignature
*Definition: parameters in brackets.*
$$`\begin{array}{lcl}
\mathit{tparams} & ::= & [\,(\mathit{tparam}~,)^*~\mathit{tparam}^?\,] \\
\mathit{tparam} & ::= & *^?~x~(:~\mathit{bound})^?~(= \mathit{arg})^? \mid * \mid /\!/ \\
\mathit{bound} & ::= & K~(\&~K)^* \mid \mathit{type}
\end{array}`
The parameters before `//` take their arguments only from the types of a
call's arguments, and those after `*`, or after a parameter `*ns`, only by
name. Whether a single name after `:` is a trait or the type of a value
depends on its declaration. A bound `K` may also be a function type that is
not `thin`, as in `F: def(Int) -> Int & Copyable`. A declaration whose parameters are only types
with their bounds is a generic one, and the program keeps any other's
parameters with the claim after its `where`. A text after the claim,
`where c else "…"`, is for the message of an error alone.
:::

:::readable MojoGrimoire.Parse.constValue MojoGrimoire.Parse.constNames MojoGrimoire.Parse.constType MojoGrimoire.Parse.constDecl MojoGrimoire.Parse.ctConstant MojoGrimoire.Parse.ctAssert
*Definition: constants and claims.*
$$`\begin{array}{lcl}
\mathit{const} & ::= & \mathsf{comptime}~x~(,~x)^*~\mathit{tparams}^?~(: \mathit{bound})^?~(= (e \mid \mathit{type}))^? \\
\mathit{claim} & ::= & \mathsf{comptime~assert}~e~(,~e)^?
\end{array}`
The $`\mathit{bound}` is that of a parameter: traits joined by `&`, or a type.
What reads as both a value and a type is a value. A constant without a value
is a member of a trait. A constant in a block has a value and no parameters.
`comptime a, b = e` declares two constants from the parts of one tuple.
A string literal alone on the line after a constant of the file, a struct or a
trait is its docstring.
:::

```pins
MojoGrimoire.Parse.ctParams 8792938530327420383

MojoGrimoire.Parse.paramBound 16163906451377023193

MojoGrimoire.Parse.markInferred 2004524524627171262

MojoGrimoire.Parse.plainTypeParams? 12091027679321870816

MojoGrimoire.Parse.ctClaims 17166152635217171283

MojoGrimoire.Parse.addSignature 6130417844818587582

MojoGrimoire.Parse.constValue 14225108803560291616

MojoGrimoire.Parse.constNames 1781052118234165197

MojoGrimoire.Parse.constDecl 2189746533969533072

MojoGrimoire.Parse.ctConstant 11046651858212141394

MojoGrimoire.Parse.ctAssert 7821497056807620193

MojoGrimoire.Parse.constType 6468045576978324897

MojoGrimoire.Parse.boundName 2835737795456299521
```
