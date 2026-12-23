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
name of its parameter and `=`.
:::

:::readable MojoGrimoire.Parse.spellToken MojoGrimoire.Parse.endsValue MojoGrimoire.Parse.spaced MojoGrimoire.Parse.spell MojoGrimoire.Parse.closedBrackets MojoGrimoire.Parse.bracketText MojoGrimoire.Parse.typeSuffix
*Definition: names with arguments.* A name with arguments in brackets, such
as `Box[Int]` or `f[n + 1, b=True]`, is a name of its own, whose text has one
spelling whatever spaces the file has. Two spellings of one argument are the
same name; `P[1 + 2]` and `P[3]` are two names, though they are one type. A
type may have members after its brackets, as in `Box[Int].T`.
:::

:::readable MojoGrimoire.Parse.importedGenerics MojoGrimoire.Parse.ownName
*Rule: types that need an import.* `DictEntry[K, V]` is the type of the
pairs of a dictionary only in a file that imports `DictEntry`. In any other
file it is a type of that name that the program declares, or none, although
the program may have such pairs.
:::

:::readable MojoGrimoire.Parse.appliedPlace
*Rule: brackets after a name in an expression.* After a name that is no
variable, or after the name of a member, brackets hold arguments when they
hold several of them, one with the name of its parameter, a type that is
no value, or nothing before the arguments of a call, as in `f[](x)`. A single value, or a slice, reads as an index, and is an argument
when the name turns out to be a declaration with parameters.
:::

```pins

MojoGrimoire.Parse.BracketArg 5081304965211066866

MojoGrimoire.Parse.wholeArg 12536745007970972304

MojoGrimoire.Parse.bracketArg 11238569689226666641

MojoGrimoire.Parse.bracketArgs 2227286424235299416

MojoGrimoire.Parse.spellToken 7869356166042182609

MojoGrimoire.Parse.endsValue 16788541636591004927

MojoGrimoire.Parse.spaced 18179702474526084531

MojoGrimoire.Parse.spell 16912124014630057567

MojoGrimoire.Parse.closedBrackets 3244943533314480494

MojoGrimoire.Parse.bracketText 13831638157349042690

MojoGrimoire.Parse.typeSuffix 7830648190242919937

MojoGrimoire.Parse.appliedPlace 13310787564490909017
```
