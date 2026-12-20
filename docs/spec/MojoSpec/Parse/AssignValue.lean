import VersoManual
import MojoGrimoire.Parse.AssignValue
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders
`MojoGrimoire.Parse.AssignValue` (ADR-2026-11-15-2030). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Values that assignments store: readable blocks" =>

:::moduleDocs
:::

The value that an assignment stores is read in the order that this
section gives, before the statement stores it.

:::readable MojoGrimoire.Parse.eagerValue
*Definition: the value of a setter.* The value $`v` of $`q[i] = v` is
read as it is evaluated, before the getters of the subscripts read late
in $`i`, as Mojo does: a subscript read late there is a call of
its getter as a method.
:::

:::readable MojoGrimoire.Parse.eagerElems MojoGrimoire.Parse.eagerList MojoGrimoire.Parse.standing
*Rule: a literal that stands.* Where a literal initializes a list, an
array or an $`\mathsf{Int}` in a declaration of a variable, a typed discard, an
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

:::readable MojoGrimoire.Parse.writtenSetter
*Rule: a setter called by name.* `S.__setitem__(q, i, v)` on a line of its
own is the method call `q.__setitem__(i, v)`. Only the assignment
`q[i] = v` checks the type of `v` against what the getter gives.
:::

```pins
MojoGrimoire.Parse.eagerValue 5018456125410265538

MojoGrimoire.Parse.keptLiteral 7299815955385792324

MojoGrimoire.Parse.eagerElems 1675798900515978793

MojoGrimoire.Parse.eagerList 6816369364459151562

MojoGrimoire.Parse.standing 6761066919288675574

MojoGrimoire.Parse.writtenSetter 14187574788024798139
```
