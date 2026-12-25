import VersoManual
import MojoGrimoire.Check.Folded
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Check.Folded`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Constant tests: readable blocks" =>

:::moduleDocs
:::

Constant tests. Mojo folds a test whose value it knows from literals
alone, such as `True`, `1`, `not 0` or `1 < 2`. Code that such a test rules
out is no use of the values it names, makes no call that is instantiated,
and reaches no body in another file. Appendix A lists the open question
about type validation and instantiation of a skipped logical operand.
Integer literal expressions compute at full precision. Any other test, of
a number or a list say, means the same in a program with a constant test
as in one without.

:::readable MojoGrimoire.Check.Folding MojoGrimoire.Check.comparison MojoGrimoire.Check.Folding.binary
*Definition: the value of a test.* A walk of an expression finds its value
when it is an integer literal expression, at full precision, and its truth
value when it is a constant test. Arithmetic on integer literals has a value,
$`\mathsf{true}` as a test when it is not zero. A comparison of two
integer literal expressions, or of two constant tests with
$`\mathsf{False}` first, is a constant test. An $`\mathsf{and}` or an
$`\mathsf{or}` is one when its left operand decides it, or when both
operands are constant.
:::

:::readable MojoGrimoire.Check.Expr.folding
*Definition: constant tests.* A $`\mathsf{Bool}` literal, an integer literal
expression, with a sign or not, and $`\mathsf{not}`, $`\mathsf{truth}`,
$`\mathsf{and}`, $`\mathsf{or}` and comparisons of constant tests are
constant tests. This walk takes a few more shapes as constant than Mojo
folds, such as `1 and 2`. A temporary fill or an expression cleanup keeps
the value of what it holds.
:::

```pins
MojoGrimoire.Check.Folding 16731956355220642301

MojoGrimoire.Check.comparison 7118182877494530125

MojoGrimoire.Check.Folding.binary 875696051917006799

MojoGrimoire.Check.Expr.folding 13418572727242490478
```
