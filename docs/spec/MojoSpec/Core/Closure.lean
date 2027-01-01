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

:::readable MojoGrimoire.Core.NestedHead MojoGrimoire.Core.NestedHead.sig MojoGrimoire.Core.NestedHead.ownNames
*Definition: heads.* The head of a `def` in a block has all the parts of a
free function's head, the type of its errors included, and may have a capture list
before its result. Without
one, or with the empty one `{}`, it declares a function that captures nothing.
With any other one it makes a value. A `lambda` has the same parts but for the
name, the decorators and the claim, and may leave out the types. The names of its parameters and of those in brackets are its own.
The origin of a result `ref[s.n] Int` names parameters or parts of them, as in a free
function, or variables of the function around it.
:::

:::readable MojoGrimoire.Core.heldReference MojoGrimoire.Core.nestedCall MojoGrimoire.Core.closureStart MojoGrimoire.Core.isClosureName MojoGrimoire.Core.capturedName MojoGrimoire.Core.isCapturedName MojoGrimoire.Core.lambdaCall MojoGrimoire.Core.convOrder MojoGrimoire.Core.kindOrder MojoGrimoire.Core.paramExpr MojoGrimoire.Core.bracketExpr MojoGrimoire.Core.raisingExpr MojoGrimoire.Core.decoratorArgExpr MojoGrimoire.Core.decoratorExpr MojoGrimoire.Core.headNumber MojoGrimoire.Core.NestedHead.toExprs MojoGrimoire.Core.nestedStmt MojoGrimoire.Core.lambdaExpr
*Definition: marks.* The abstract syntax writes a `def` in a block as an
`if` whose condition is the head under the mark `$def`, and a `lambda` as a
call of the mark `$lambda` with its body and its head. No program can write
these marks. The head may hold a number, which tells the function from every other one of the program. The struct that a closure becomes has a name of its own kind too, and so have the
parameters for the variables that it refers to. A field of the closure that is a captured reference has the type `heldReference`.
:::

:::readable MojoGrimoire.Core.Expr.text? MojoGrimoire.Core.exprParam? MojoGrimoire.Core.exprBracket? MojoGrimoire.Core.exprCapture? MojoGrimoire.Core.exprRaising? MojoGrimoire.Core.exprDecoratorArg? MojoGrimoire.Core.exprDecorator? MojoGrimoire.Core.exprDecorators? MojoGrimoire.Core.NestedHead.ofExprs? MojoGrimoire.Core.Stmt.nested? MojoGrimoire.Core.Expr.lambda?
*Definition: reading the marks.* The head and the body can be read back from
what the marks hold.
:::

:::readable MojoGrimoire.Core.familyCall MojoGrimoire.Core.localFamily?
*Definition: constants with parameters in a block.* `comptime M[n: Int] = e` in a
block has a head as well, which its value holds.
:::

:::readable MojoGrimoire.Core.Param.isCalledClosure
*Rule: a body that changes what the closure holds.* The body may change a variable that it captures by `var` as it may change one of its own. The variable outside
does not change. A closure in memory keeps the change, so the next call sees it, and a copy of the closure has the value of the moment and is apart
from then on. Each call of a closure in registers works on a copy of the closure, so it starts from what was captured: with `n` of `1`,
three calls of `def step() {var n} -> Int: n += 1; return n` give `2` each. At compile time every change lasts. A call reads the closure, so two arguments of one call
may be the same closure. A variable that the body moves away and does not fill again is `uninitializedAtExit`.
:::

```pins
MojoGrimoire.Core.heldReference 5292202813536833275

MojoGrimoire.Core.Capture 15691905324836400777

MojoGrimoire.Core.NestedHead 5719135930969643369

MojoGrimoire.Core.nestedCall 3532559523427033026

MojoGrimoire.Core.lambdaCall 16819385646084807526

MojoGrimoire.Core.convOrder 7671469836126933201

MojoGrimoire.Core.kindOrder 10191783239946001260

MojoGrimoire.Core.paramExpr 2961664703795839074

MojoGrimoire.Core.bracketExpr 5271417022638628358

MojoGrimoire.Core.NestedHead.toExprs 15299880561065872722

MojoGrimoire.Core.nestedStmt 2654429568113534154

MojoGrimoire.Core.lambdaExpr 18307993223201361221

MojoGrimoire.Core.Expr.text? 15674240541261739858

MojoGrimoire.Core.exprParam? 6450106680654453495

MojoGrimoire.Core.exprBracket? 13618656666838191655

MojoGrimoire.Core.exprCapture? 13271738698684859939

MojoGrimoire.Core.NestedHead.ofExprs? 4273751259010888485

MojoGrimoire.Core.Stmt.nested? 3955561249131529491

MojoGrimoire.Core.Expr.lambda? 11655918608500524382

MojoGrimoire.Core.closureStart 15592385544177219212

MojoGrimoire.Core.isClosureName 14074992355523364227

MojoGrimoire.Core.decoratorArgExpr 9485979329744915750

MojoGrimoire.Core.decoratorExpr 12265158152103770572

MojoGrimoire.Core.exprDecoratorArg? 9077176529822969458

MojoGrimoire.Core.exprDecorator? 16583098765125888390

MojoGrimoire.Core.exprDecorators? 12742929545110046459

MojoGrimoire.Core.familyCall 14000425633756229554

MojoGrimoire.Core.localFamily? 595779406786681874

MojoGrimoire.Core.raisingExpr 8372023060217988971

MojoGrimoire.Core.exprRaising? 15964865809078672297

MojoGrimoire.Core.capturedName 15597818288936547108

MojoGrimoire.Core.isCapturedName 8043994060979066848

MojoGrimoire.Core.NestedHead.sig 16717265987676727783

MojoGrimoire.Core.NestedHead.ownNames 10188265125494578439

MojoGrimoire.Core.Param.isCalledClosure 245156347315887672

MojoGrimoire.Core.headNumber 528486639284546493
```
