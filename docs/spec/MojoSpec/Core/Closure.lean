import VersoManual
import MojoGrimoire.Core.Closure
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Functions inside functions: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Core.Capture
*Definition: captures.* An entry of a capture list says how a function inside
another takes hold of the variables around it: `imm x` reads `x`, `mut x`
changes it, `ref x` refers to it with the access that the function around it
has, and `var x` makes a copy when the `def` runs, or takes the value with
`var x^`. An entry without a variable, such as `imm` alone, stands for all the
variables that the body uses and the list does not name.
:::

:::readable MojoGrimoire.Core.NestedHead
*Definition: heads.* The head of a `def` in a block has all the parts of a
free function's head, the type of its errors included, and may have a capture list
before its result. Without
one, or with the empty one `{}`, it declares a function that captures nothing.
With any other one it makes a value. A `lambda` has the same parts but for the
name, the parameters in brackets and the claim, and may leave out the types.
The origin of a result `ref[s.n] Int` names parameters or parts of them, as in a free
function, or variables of the function around it. The decorators on the lines before a `def` are parts of
its head too.
:::

:::readable MojoGrimoire.Core.closureStart MojoGrimoire.Core.isClosure
*Definition: the types of closures.* Each `def` that makes a value has a type of its own, a
struct whose name no other `def` gives.
:::

:::readable MojoGrimoire.Core.nestedCall MojoGrimoire.Core.lambdaCall MojoGrimoire.Core.lambdaSet MojoGrimoire.Core.convOrder MojoGrimoire.Core.kindOrder MojoGrimoire.Core.paramExpr MojoGrimoire.Core.bracketExpr MojoGrimoire.Core.raisingExpr MojoGrimoire.Core.NestedHead.toExprs MojoGrimoire.Core.nestedStmt MojoGrimoire.Core.lambdaExpr
*Definition: marks.* The abstract syntax writes a `def` in a block as an
`if` whose condition is the head under the mark `$def`, and a `lambda` as a
call of the mark `$lambda` with its body and its head. No program can write
these marks. The body of a `lambda` may be an assignment, `x = e`, which is
the call `$set(x, e)`.
:::

:::readable MojoGrimoire.Core.Expr.text? MojoGrimoire.Core.exprParam? MojoGrimoire.Core.exprBracket? MojoGrimoire.Core.exprCapture? MojoGrimoire.Core.exprRaising? MojoGrimoire.Core.NestedHead.ofExprs? MojoGrimoire.Core.Stmt.nested? MojoGrimoire.Core.Expr.lambda?
*Definition: reading the marks.* The head and the body can be read back from
what the marks hold.
:::

:::readable MojoGrimoire.Core.familyCall MojoGrimoire.Core.localFamily?
*Definition: constants with parameters in a block.* `comptime M[n: Int] = e` in a
block has a head as well, which its value holds.
:::

```pins
MojoGrimoire.Core.Capture 15691905324836400777

MojoGrimoire.Core.NestedHead 8342605768034863896

MojoGrimoire.Core.nestedCall 3532559523427033026

MojoGrimoire.Core.lambdaCall 16819385646084807526

MojoGrimoire.Core.lambdaSet 8371766395140419458

MojoGrimoire.Core.convOrder 7671469836126933201

MojoGrimoire.Core.kindOrder 10191783239946001260

MojoGrimoire.Core.paramExpr 2961664703795839074

MojoGrimoire.Core.bracketExpr 5271417022638628358

MojoGrimoire.Core.NestedHead.toExprs 11263318806822986311

MojoGrimoire.Core.nestedStmt 15770733216164552540

MojoGrimoire.Core.lambdaExpr 18307993223201361221

MojoGrimoire.Core.Expr.text? 15674240541261739858

MojoGrimoire.Core.exprParam? 6450106680654453495

MojoGrimoire.Core.exprBracket? 13618656666838191655

MojoGrimoire.Core.exprCapture? 13271738698684859939

MojoGrimoire.Core.NestedHead.ofExprs? 2100150072749616169

MojoGrimoire.Core.Stmt.nested? 3955561249131529491

MojoGrimoire.Core.Expr.lambda? 11655918608500524382

MojoGrimoire.Core.familyCall 14000425633756229554

MojoGrimoire.Core.localFamily? 595779406786681874

MojoGrimoire.Core.raisingExpr 10558385644611123407

MojoGrimoire.Core.exprRaising? 11302868201827837544

MojoGrimoire.Core.closureStart 10295585272751171686

MojoGrimoire.Core.isClosure 11954715750105909912
```
