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

:::moduleDocs
:::

The names, keywords and types of the concrete syntax. A type that a
program leaves implicit is written $`?` here; the section on type
inference says which type it stands for.

:::readable MojoGrimoire.Parse.loopExits MojoGrimoire.Parse.keywords MojoGrimoire.Parse.name MojoGrimoire.Parse.memberName MojoGrimoire.Parse.fnRemoved MojoGrimoire.Parse.declName
*Definition: names.* A name is an identifier token that is not a keyword:
`def`, `fn`, `struct`, `var`, `ref`, the control-flow words, the boolean
operators and literals, the argument conventions `mut`, `out` and
`deinit`, and `raises`. `imm`, `read` and `owned` are names, and `imm`
and `read` mean a convention only where a parameter starts. `break` and
`continue` (`loopExits`) are keywords, so that a variable, a parameter,
a function or a field of either name is a syntax error. A method's name
in a struct and the name after `.` may be any identifier, a keyword
included (`memberName`). `fn` is no longer part of Mojo: where a
function, a method, a statement or an expression starts, and as the
name of a `var` or `ref` declaration, which then reads as an
expression, `fn` is the syntax error "`fn` has been removed; use `def`
instead" (`fnRemoved`, `declName`).
:::

:::readable MojoGrimoire.Parse.ty MojoGrimoire.Parse.typeArgument
*Definition: types.*

$$`\begin{array}{lcl}
\mathit{type} & ::= & \mathsf{Int} \mid \mathsf{Bool} \mid \mathsf{None} \\
 & \mid & \mathsf{List}[\mathit{type}] \mid \mathsf{Array}[\mathit{type}, n] \\
 & \mid & \mathit{name}
\end{array}`

The size $`n` of an array is an integer literal. Any other name is the
name of a struct, which validation looks up. In the syntax, $`?` stands
for a type that the program leaves to inference. $`\mathsf{None}` as the
type argument of a list or an array is a value where Mojo expects a
type, which is invalid: `typeArgument` reads it as $`?`, which validation
rejects as `invalidType`.
:::

```pins
MojoGrimoire.Parse.loopExits 13999457515259845351

MojoGrimoire.Parse.keywords 3405403498051927731

MojoGrimoire.Parse.name 2010506954610408850

MojoGrimoire.Parse.memberName 322983900042013972

MojoGrimoire.Parse.fnRemoved 2049785970913906867

MojoGrimoire.Parse.declName 14071805188070828739

MojoGrimoire.Parse.ty 11937423967197996019

MojoGrimoire.Parse.typeArgument 2436857757630965073
```
