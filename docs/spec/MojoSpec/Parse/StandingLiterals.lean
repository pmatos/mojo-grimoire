import VersoManual
import MojoGrimoire.Parse.StandingLiterals
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders
`MojoGrimoire.Parse.StandingLiterals` (ADR-2026-11-15-2030). Each block
explains declarations of that module and pins their fingerprint; the build
fails when the Lean changes under it.
-/

#doc (Manual) "Literals that give a value: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.eagerElems MojoGrimoire.Parse.eagerList MojoGrimoire.Parse.standing
*Rule: a literal that stands.* Where a literal initializes a list, an
array, a vector or an $`\mathsf{Int}` in a declaration of a variable, a typed discard, an
assignment or a `return` that gives its type, each of its elements is read in its turn, at any depth. So a subscript read late is a
call of its getter as a method there too: in
`var q: List[Int] = [g[1], bump(g.v)]`, the getter runs before `bump`.
A literal that gives a variable its type reads such a subscript late.
An element $`[e]` expected as an $`\mathsf{Int}`, whose element has that
type, stays a literal $`[e]_{\mathsf{Int}}` there and is built in its turn:
`var ys: List[Int] = [[x], inc(x)]` reads `x` before `inc` changes it.
Anywhere else, as in an argument, it is `e` itself.
:::

:::readable MojoGrimoire.Parse.keptLiteral
*Rule: a literal as the value of an element.* An element of an
$`\mathsf{Int}` takes its value as an argument of its setter. A literal
$`[e]` given to it stays a literal, which is an operation: it is done with
what $`e` reads before the setter reads the index.
:::

```pins
MojoGrimoire.Parse.keptLiteral 11894806174459780992

MojoGrimoire.Parse.eagerElems 3446716988315523226

MojoGrimoire.Parse.eagerList 9841241705348006618

MojoGrimoire.Parse.standing 5970621618773761584
```
