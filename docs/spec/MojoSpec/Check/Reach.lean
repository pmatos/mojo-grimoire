import VersoManual
import MojoGrimoire.Check.Reach
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Literal conditions and reachable paths" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.FlowLiteral MojoGrimoire.Check.FlowLiteral.truth MojoGrimoire.Check.FlowLiteral.unary MojoGrimoire.Check.FlowLiteral.ordered MojoGrimoire.Check.FlowLiteral.binary MojoGrimoire.Check.flowLiteral
A Boolean literal, an integer literal, arithmetic on integer literals, comparisons of two such integers or two Booleans, and a sign, negation or a truth test of one of these values can decide a path. Arithmetic keeps the exact integer until conversion. For example, `2 + 3 < 4` rules out a branch. A test of a variable leaves both paths possible, even when its initial value is a literal.
:::

:::readable MojoGrimoire.Check.scalarLike MojoGrimoire.Check.scalarFlow MojoGrimoire.Check.scalarLiteral
Numbers of one integer type decide a path in the same way: `UInt32(1) + 1 == 2`, `~UInt8(7) > 0` or `True ^ False`. The arithmetic is that of the type, so it wraps around. A division, a remainder,
a power, a conversion of a value, a bound such as `Int.MAX` and an operation on floating-point numbers are calls, and leave both paths possible.
:::

:::readable MojoGrimoire.Check.canTake
A literal condition keeps only the edge for its value. No inner test can reopen an unreachable path. Names and types are still required along every path.
:::

:::readable MojoGrimoire.Check.shortCircuit
*Rule: the right operand of a literal.* In `True or b` and `False and b` the
operand $`b` never runs. Its names and types are checked, and so is what it
may raise, since those errors come from the text of the program. A value read in it need not
be initialized, and nothing in it is
instantiated: a literal of `Int`s of the wrong length, a float literal where an `Int`
is expected and a constant index past the end of an array are no errors there, and a function
that is called only there has no body that is checked for them. The left operand can be
a sum or a comparison of literals, or `not` one of these. An $`\mathsf{and}` or an $`\mathsf{or}` of two literals
is no literal, and neither is a call such as `Bool(True)`. A conjunction or disjunction used as the condition of a statement still leaves both branches possible.
:::

:::readable MojoGrimoire.Check.checkCallee
*The effect of a call.* A call of a function that raises needs permission to
raise its type of error, and marks the edge that it leaves by. In a handler that
no error reaches the result of such a call has no value, so a call that gives
one is `uninitializedUse`. A subscript read late that is an operand is called with the operation that takes it,
so that it may not raise is reported after the errors of that operation (`rejectOwed`).
:::

```pins
MojoGrimoire.Check.scalarLike 17355370830509831680

MojoGrimoire.Check.scalarFlow 9994681705298720799

MojoGrimoire.Check.scalarLiteral 13719891494325576543

MojoGrimoire.Check.FlowLiteral 16601176972134882798

MojoGrimoire.Check.FlowLiteral.truth 5520459582159077229

MojoGrimoire.Check.FlowLiteral.unary 9870913300342118500

MojoGrimoire.Check.FlowLiteral.ordered 14853269369632154268

MojoGrimoire.Check.FlowLiteral.binary 7944979259846879009

MojoGrimoire.Check.flowLiteral 6067727566268822519

MojoGrimoire.Check.canTake 744450024230921119

MojoGrimoire.Check.shortCircuit 18196642858729402467

MojoGrimoire.Check.checkCallee 4628102142650222977
```
