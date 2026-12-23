import VersoManual
import MojoGrimoire.Parse.Constants
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The syntax of parameters and constants: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.ctParams MojoGrimoire.Parse.paramBound MojoGrimoire.Parse.markInferred MojoGrimoire.Parse.plainTypeParams? MojoGrimoire.Parse.ctClaims MojoGrimoire.Parse.addSignature
*Definition: parameters in brackets.*
$$`\begin{array}{lcl}
\mathit{tparams} & ::= & [\,(\mathit{tparam}~,)^*~\mathit{tparam}^?\,] \\
\mathit{tparam} & ::= & *^?~x~(:~\mathit{bound})^?~(= \mathit{arg})^? \mid * \mid /\!/ \\
\mathit{bound} & ::= & K~(\&~K)^* \mid \mathit{type}
\end{array}`
The parameters before `//` take their arguments only from the types of a
call's arguments, and those after `*`, or after a parameter `*ns`, only by
name. Whether a single name after `:` is a trait or the type of a value
depends on its declaration. A declaration whose parameters are only types
with their bounds is a generic one, and the program keeps any other's
parameters with the claim after its `where`.
:::

:::readable MojoGrimoire.Parse.constValue MojoGrimoire.Parse.constNames MojoGrimoire.Parse.constDecl MojoGrimoire.Parse.ctConstant MojoGrimoire.Parse.ctAssert
*Definition: constants and claims.*
$$`\begin{array}{lcl}
\mathit{const} & ::= & \mathsf{comptime}~x~(,~x)^*~\mathit{tparams}^?~(:\mathit{type})^?~(= (e \mid \mathit{type}))^? \\
\mathit{claim} & ::= & \mathsf{comptime~assert}~e~(,~e)^?
\end{array}`
What reads as both a value and a type is a value. A constant without a value
is a member of a trait. A constant in a block has a value and no parameters.
`comptime a, b = e` declares two constants from the parts of one tuple.
A string literal alone on the line after a constant of the file, a struct or a
trait is its docstring.
:::

```pins

MojoGrimoire.Parse.ctParams 7672699526814707252

MojoGrimoire.Parse.paramBound 5330742183512727420

MojoGrimoire.Parse.markInferred 124950560520410965

MojoGrimoire.Parse.plainTypeParams? 10168490954453813885

MojoGrimoire.Parse.ctClaims 7310620228979859833

MojoGrimoire.Parse.addSignature 5308476095447078240

MojoGrimoire.Parse.constValue 13619150827241864524

MojoGrimoire.Parse.constNames 15031215989726214990

MojoGrimoire.Parse.constDecl 16631212709242564632

MojoGrimoire.Parse.ctConstant 3510657832515224446

MojoGrimoire.Parse.ctAssert 9537459671481774495
```
