import VersoManual
import MojoGrimoire.Core.Callees
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Callees that name a method" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Core.methodCallee MojoGrimoire.Core.dotParts MojoGrimoire.Core.calleeMethod MojoGrimoire.Core.setterCallee MojoGrimoire.Core.reflectedCallee MojoGrimoire.Core.operandTurns MojoGrimoire.Core.inPlaceOperator MojoGrimoire.Core.inPlaceCallee
*Definition: method callees.* A call may name the method $`m` of the
struct $`S` as a function, $`S.m`, which takes the receiver as its first
argument, as Mojo's $`S.m(r, \ldots)` does: inference makes such a call of
an operator or a call whose operand is a struct that declares the
method, and of a method call written through the struct's name,
$`S.m(r, \ldots)`. A reflected callee $`{\sim}S.m` swaps the
method's first two parameters: a reflected operator, such as $`a + b`
that calls $`b.\mathtt{\_\_radd\_\_}(a)`, evaluates its operands left to
right and passes the right one as the receiver (`reflectedCallee`). Its
operands have turns, as those of a call whose arguments are given by keyword
do (`operandTurns`). No name of a program
holds `.` or `~`, so no such callee names a function or a struct. A dot inside the
brackets of a type, as in `SIMD[DType.int8, 4]`, separates nothing. The
name of an instance of a generic method, such as $`S.m[T]`, follows the struct's.
The setter callee is the one that $`q[i] = e` calls. The
in-place callees, such as those of `__iadd__` and `__ilshift__`, are those
that $`p \mathrel{+}= e`, $`p \mathrel{<<}= e` and the other in-place
operators call.
:::

```pins
MojoGrimoire.Core.methodCallee 16943423859498266162

MojoGrimoire.Core.dotParts 5535232579397512784

MojoGrimoire.Core.calleeMethod 6793433009822997282

MojoGrimoire.Core.setterCallee 12877042547002268821

MojoGrimoire.Core.reflectedCallee 15181925190670606095

MojoGrimoire.Core.operandTurns 16966069897498059438

MojoGrimoire.Core.inPlaceOperator 189283520860108739

MojoGrimoire.Core.inPlaceCallee 8964843172228481350
```
