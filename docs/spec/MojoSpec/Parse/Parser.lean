import VersoManual
import MojoGrimoire.Parse.Parser
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Parse.Parser`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Names, keywords and types: readable blocks" =>

:::moduleDocs (fingerprint := "11337901759917628482")
:::

The names, keywords and types of the concrete syntax. A type that a
program leaves implicit is written $`?` here; the section on type
inference says which type it stands for.

:::readable MojoGrimoire.Parse.loopExits MojoGrimoire.Parse.keywords MojoGrimoire.Parse.name MojoGrimoire.Parse.memberName MojoGrimoire.Parse.fnRemoved MojoGrimoire.Parse.declName (fingerprint := "7818567949236812804")
*Definition: names.* A name is an identifier token that is not a keyword:
`def`, `fn`, `struct`, `var`, `ref`, the control-flow words, the boolean
operators and literals, the argument conventions `mut`, `out` and
`deinit`, and `raises`. `imm`, `read` and `owned` are names, as in the
compiler; the parser reads `imm` and `read` specially where a parameter
starts. `break` and `continue` (`loopExits`) are keywords, so that a
variable, a parameter, a function or a field of either name is a syntax
error, as the compiler fails to parse it (#268). As in the compiler, a
method's name in a struct and the name after `.` may be any identifier,
a keyword included (`memberName`, #278). The compiler removed `fn` and
fails to parse it: where a function, a method, a statement or an
expression starts, and as the name of a `var` or `ref` declaration, which
the compiler reads as an expression, `fn` is the syntax error "`fn` has
been removed; use `def` instead" (`fnRemoved`, `declName`, #434).
:::

:::readable MojoGrimoire.Parse.ty MojoGrimoire.Parse.typeArgument (fingerprint := "12998033184445009965")
*Definition: types.*

$$`\begin{array}{lcl}
\mathit{type} & ::= & \mathsf{Int} \mid \mathsf{Bool} \mid \mathsf{None} \\
 & \mid & \mathsf{List}[\mathit{type}] \mid \mathsf{Array}[\mathit{type}, n] \\
 & \mid & \mathit{name}
\end{array}`

The size $`n` of an array is an integer literal. Any other name is the
name of a struct, which the checker looks up. In the
parser's output, $`?` stands for a type that the program leaves to
inference (#131). $`\mathsf{None}` as the type argument of a list or an
array is a value where Mojo expects a type, which the compiler rejects:
`typeArgument` reads it as $`?`, which the checker rejects as `invalidType`
(#183).
:::
