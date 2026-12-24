import VersoManual
import MojoGrimoire.Parse.TypeOf
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Parse.TypeOf`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "The type of an expression: readable blocks" =>

:::moduleDocs
:::

`type_of(e)` is a type wherever a type is needed.

:::readable MojoGrimoire.Parse.typeOfOperand? MojoGrimoire.Parse.TyEnv.sourceNames MojoGrimoire.Parse.TyEnv.operandType MojoGrimoire.Parse.TyEnv.typesOf
*Rule: the type of an expression.* `type_of(e)` is the type of the value of
$`e`. The expression is not evaluated, so it moves and prints nothing. The
names in it are those in scope where the type stands. A variable there may have
been moved, or may have no value yet. For example, after `var y = x^`,
`var z: type_of(x) = y^` is valid.
:::

:::readable MojoGrimoire.Parse.TyEnv.plainOperand MojoGrimoire.Parse.TyEnv.plainOperands MojoGrimoire.Parse.TyEnv.typeOfOutside
*Definition: operands in the subset.* The operand is in the subset when it is
a place, a literal in quotes or a Boolean, a list of such operands, an operator
whose operands have one type or a literal number beside a number, a call
whose arguments have the types of the parameters, or a method call with no
arguments. A literal number has a type of its own, which has one value, so
`type_of(5)` is outside the subset.
:::

:::readable MojoGrimoire.Parse.FunDecl.typesOf MojoGrimoire.Parse.FunDecl.typeOfOutside MojoGrimoire.Parse.signatureTypesOf
*Rule: in a signature.* A parameter is in scope in the types of the parameters
after it and in the type of the result, as in
`def f(x: Int, y: type_of(x)) -> type_of(y)`.
:::

```pins

MojoGrimoire.Parse.typeOfOperand? 18261146399090374426

MojoGrimoire.Parse.TyEnv.sourceNames 6155461121971133328

MojoGrimoire.Parse.TyEnv.operandType 5650636935155919014

MojoGrimoire.Parse.TyEnv.typesOf 7144859840644669682

MojoGrimoire.Parse.TyEnv.plainOperand 9745774968339751314

MojoGrimoire.Parse.TyEnv.plainOperands 13713137359890598055

MojoGrimoire.Parse.TyEnv.typeOfOutside 10897674076569644930

MojoGrimoire.Parse.FunDecl.typesOf 15253053228289203965

MojoGrimoire.Parse.FunDecl.typeOfOutside 13493442937429994178

MojoGrimoire.Parse.signatureTypesOf 8162186287763041979
```
