import VersoManual
import MojoGrimoire.Check.ValueCall
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Calls of values: readable blocks" =>

:::moduleDocs
:::

A function of the program named as a value, and the call of a value of a
function type.

:::readable MojoGrimoire.Check.valueCallee
*Definition: the callee of a call of a value.* The errors of a call of a
value name no function: they name its callee, the first operand.
:::

:::readable MojoGrimoire.Check.checkValueCall
*Definition: the call of a value.* A call of a value passes its callee as
its first operand, by value, then its arguments. When the callee has a
function type, which must be the type recorded in the call, the callee is
matched with a `read` parameter of that type and the arguments with the
type's parameters, in the order and with the errors of an ordinary call:
a callee that is an expression is evaluated before the arguments, and a
callee that is a place is read after them. The arguments are passed by
the type's conventions, and the call gives a value of the type's result.
Its late getters wait for it, as those of an ordinary call do.
When the callee is a C function, the kinds of what the call passes and takes
are noted. It takes every argument by reference, a number too, so no other argument may be a
pointer that can change that number (`argumentExclusivity`). A view counts only by the elements that it shows.
A callee of a function type other than the recorded one is a type
mismatch; a callee of any other type has no `__call__`: once its
arguments are typed, the call is `missingMethod`.
Brackets after the name of several functions, none of which takes any, are
`noMatchingInit` once the arguments are typed, and after the name of several methods
`noMatchingMethod`.
:::

:::readable MojoGrimoire.Check.checkErrorCall
*Raising a value.* An error carries a message. Each argument of
`Error` must be writable as text, or no initializer fits (`noMatchingInit`). The arguments are read as those of
`print` are, so a getter among them can release what it last uses, and
waits for the call. The operand of `raise`
can be the error itself or a value that supplies its text; a value that cannot
be written, such as the name of a type, is `typeMismatch`, and the only method of
its name of a value, named without a call, is `unsupportedBoundMethod`. A bare
`raise` needs a current error and propagates it again. Once its
message is made, a `raise` leaves by its error edge, and execution cannot
reach the next statement through it.
:::

:::readable MojoGrimoire.Check.leaveRaise MojoGrimoire.Check.checkThrow
*Raising an error of another type.* The error is taken from the variable that
holds it, and leaves by the edge of its type.
:::

```pins
MojoGrimoire.Check.checkErrorCall 13412876126701914829

MojoGrimoire.Check.valueCallee 9713667108084618772

MojoGrimoire.Check.checkValueCall 7740407263845697149

MojoGrimoire.Check.leaveRaise 9517848967961059635

MojoGrimoire.Check.checkThrow 12986082104382974483
```
