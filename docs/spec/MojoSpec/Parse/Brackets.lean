import VersoManual
import MojoGrimoire.Parse.Brackets
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Arguments in brackets: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.BracketArg MojoGrimoire.Parse.wholeArg MojoGrimoire.Parse.bracketArg MojoGrimoire.Parse.bracketArgs
*Definition: arguments in brackets.*
$$`\begin{array}{lcl}
\mathit{args} & ::= & [\,] \mid [\mathit{arg}~(,~\mathit{arg})^*~,^?] \\
\mathit{arg} & ::= & (x =)^?~(e \mid \mathit{type} \mid \_ \mid *)
\end{array}`
An argument is a value or a type. What reads as both is a value. `_` leaves
out one argument, and `*` those that are left. An argument may follow the
name of its parameter and `=`. No name may be given twice.
:::

:::readable MojoGrimoire.Parse.spellToken MojoGrimoire.Parse.endsValue MojoGrimoire.Parse.spaced MojoGrimoire.Parse.spell MojoGrimoire.Parse.closedBrackets MojoGrimoire.Parse.bracketText MojoGrimoire.Parse.typeSuffix
*Definition: names with arguments.* A name with arguments in brackets, such
as `Box[Int]` or `f[n + 1, b=True]`, is a name of its own, whose text has one
spelling whatever spaces the file has. Two spellings of one argument are the
same name; `P[1 + 2]` and `P[3]` are two names, though they are one type. A
type may have members after its brackets, as in `Box[Int].T`.
:::

:::readable MojoGrimoire.Parse.typeOfWord MojoGrimoire.Parse.isTypeOf MojoGrimoire.Parse.typeOfArgs MojoGrimoire.Parse.typeOfText MojoGrimoire.Parse.atTypeOf
*Definition: `type_of(e)`.* The word `type_of` with an expression or a type in
parentheses is a type, which may have members and arguments in brackets after
it, as in `type_of(p).n`. It too is a name with one spelling.
:::

:::readable MojoGrimoire.Parse.appliedPlace
*Rule: brackets after a name in an expression.* After a name that is no
variable, or after the name of a member, brackets hold arguments when they
hold several of them, one with the name of its parameter, a type that is
no value, or nothing before the arguments of a call, as in `f[](x)`. A single value, or a slice, reads as an index, and is an argument
when the name turns out to be a declaration with parameters.
:::

```pins
MojoGrimoire.Parse.BracketArg 12919917359110622083

MojoGrimoire.Parse.wholeArg 18066781991054506675

MojoGrimoire.Parse.bracketArg 6113737772778120069

MojoGrimoire.Parse.bracketArgs 9645783215740791762

MojoGrimoire.Parse.spellToken 15979801965086886131

MojoGrimoire.Parse.endsValue 14181395419073543198

MojoGrimoire.Parse.spaced 11541523582156981206

MojoGrimoire.Parse.spell 3909634552229224102

MojoGrimoire.Parse.closedBrackets 3300592510890515622

MojoGrimoire.Parse.bracketText 13417990318043128918

MojoGrimoire.Parse.typeSuffix 17896807311130682847

MojoGrimoire.Parse.appliedPlace 10677060011373676172

MojoGrimoire.Parse.typeOfWord 10437693099613494332

MojoGrimoire.Parse.isTypeOf 16098360009309501676

MojoGrimoire.Parse.typeOfArgs 10474445904002923936

MojoGrimoire.Parse.typeOfText 1953445195417491040

MojoGrimoire.Parse.atTypeOf 4200528328911365128
```
