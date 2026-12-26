import VersoManual
import MojoGrimoire.Interp.Args
import MojoGrimoire.Interp.Eval
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Interp.Args`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Arguments and helpers: readable blocks" =>

:::moduleDocs
:::

The argument and operand helpers of the evaluator that need no
evaluation of their own: the order in which the values that a call made
die, the text that `print` and `String` write, what `_ = e` evaluates, the helpers
for values and places, and `and` and `or`.

:::readable MojoGrimoire.Interp.Result.read (pin := MojoGrimoire.Interp.readRef)
*Definition: the value of a result.* A call's result gives its value, or
the value its reference points to. Reading a list for its length or to
locate an element need not read all its elements.
:::


:::readable MojoGrimoire.Interp.explicitBuiltinCopy
A built-in `copy` method with no arguments denotes an explicit copy of
its receiver. The receiver's type resolves the method before the
receiver is evaluated. A struct's declared `copy` method runs its own
body. A variable moved out at its last use is the transfer of the
variable (`Expr.asTransfer`).
:::



:::readable MojoGrimoire.Interp.Made MojoGrimoire.Interp.CallTemps MojoGrimoire.Interp.tempNumber MojoGrimoire.Interp.fillOrder MojoGrimoire.Interp.madeBy MojoGrimoire.Interp.dropMade
*Definition: what a call makes.* Once a call returns, and its caller has
destroyed the values that die before them, the values it made die the
last made first, as Mojo does; the temporaries of the subscripts read
late passed `mut` are not among them, as they are written back. They are its temporary
arguments, made as its arguments are evaluated, in order; the hidden
variables of the temporary origin arguments made in its arguments that die
there, each filled as its argument is evaluated, before the
argument's own temporary; and the temporaries of its subscripts read late,
made after all of these, when their getters are called, by the turns of the
arguments. The hidden
variables are taken in the order their numbers give, the order they are
filled (`fillOrder`). So
`g(S(1), b[2], S(3))` with `b[2]` read late destroys `b[2]`'s temporary,
then `S(3)`, then `S(1)`.

The hidden variables of the arguments fall into two groups (`CallTemps`):
those filled as their argument is evaluated, and those that hold the list
of a literal that a view shows. The second group is made with the
subscripts read late, since such a list is built once every argument is
evaluated. So `g([S(1)], mk())`, whose parameters are views, destroys the
list of the literal before the one that `mk` returns.
:::

:::readable MojoGrimoire.Interp.destroyerCall MojoGrimoire.Interp.destroyWritten MojoGrimoire.Interp.destroyWith MojoGrimoire.Interp.Written MojoGrimoire.Interp.writtenArgs MojoGrimoire.Interp.writtenTemps MojoGrimoire.Interp.Written.value
*Definition: the arguments of a write.* The arguments are evaluated in order and
then read in the rounds above, a place without a copy. A value that an
argument of `print`, `String` or `write` makes is a temporary: it is destroyed once
the text is written, after the line comes out, the last made first. A literal is
made after every argument is evaluated.
:::

:::readable MojoGrimoire.Interp.writtenParts MojoGrimoire.Interp.writtenLine MojoGrimoire.Interp.declareWith MojoGrimoire.Interp.discardWith MojoGrimoire.Interp.discardDeclWith (pin := MojoGrimoire.Interp.placePart) (pin := MojoGrimoire.Interp.placeResult)
*Definition: four statements.* `print` evaluates its operands in order,
then reads them in the rounds above, and writes the line of their values
narrowed to their type, and of its string literals as they are, separated
by spaces, piece by piece (the section on writers). The String constructor reads the same writable operands
with the same timing and joins their text with no separator. It writes all
of them to a counter, to find the length of the text, and then writes them again, so a
`print` inside `write_to` comes out twice. A text of more than 23 bytes
is then written to a buffer, not to a `String` (the section on writers).
$`\_ = e` resolves a place with all its indices. This preserves
the effects of each index without requiring a reference to a computed
integer. For any other expression it evaluates $`e` and destroys
the value it gives. A returned reference belongs to its owner.
A declaration of $`x`
binds $`x` to a new cell that holds the value of its initializer, or the
blank of its type. The typed discard $`\_ : t = e` runs as $`\_ = e`, with
a literal built as in a declaration, and $`\_ : t` runs nothing.
:::

:::readable MojoGrimoire.Interp.diesFirst
*Definition: a result that dies first.* A call that is a statement of its own gives a value that nobody keeps. It dies before the temporaries
of the call, unless the call may raise: the value is there only once such a call is done, and they have died by then.
:::

:::readable MojoGrimoire.Interp.Result.taken
*Definition: a result that is taken.* A `var` parameter and a variable take the value that a
call returns, and a copy of what a returned reference names.
:::

:::readable MojoGrimoire.Interp.Result.owned
*Definition: the result a caller owns.* A call that returns a value gives
it to its caller; one that returns a reference gives nothing the caller
owns.
:::

:::readable MojoGrimoire.Interp.asInt MojoGrimoire.Interp.asBool MojoGrimoire.Interp.lookupVar MojoGrimoire.Interp.fillTemp
*Definition: helpers.* An index is an $`\mathsf{Int}`, and an integer
literal becomes one here by wrapping to 64 bits; a condition a
$`\mathsf{Bool}`, and a variable is looked up in scope; anything else is
stuck. A temporary that the destruction of values names is moved into its hidden
variable, which must still be blank, and passed as its place (`fillTemp`). The
condition of a loop fills it anew at each test, and a pointer, which is never
destroyed, may still be there from the test before.
:::


:::readable MojoGrimoire.Interp.intElem
*Definition: an element of an $`\mathsf{Int}`.* A place `q[i]` whose base
`q` is an $`\mathsf{Int}` names that $`\mathsf{Int}`'s one element, and
gives the base and the index.
:::

:::readable MojoGrimoire.Interp.testedResult
*Definition: a tested operand.* $`\mathsf{not}` and $`\mathsf{truth}`
test what their operand gives: a reference is read in place, and a
temporary value is destroyed once it is tested, before the result is
used.
:::

:::readable MojoGrimoire.Interp.copiedTest
*Definition: a copied test.* A test of a struct operand that inference
made, a call of a `__bool__` whose `self` is `var`, gives `self` a copy
of its operand when it is the left operand of `and` or `or`, as Mojo does, since that operand may be the result; a temporary operand
is destroyed once it is copied, before `__bool__` runs.
:::

:::readable MojoGrimoire.Interp.listMethodOn
*Definition: the methods of a list.* `append` adds a value at the end of a
list, growing storage if needed. Removing an element keeps that storage.
`pop()` removes the last element and gives it back, failing with
$`\mathsf{indexOutOfBounds}` on an empty list, and `pop(i)` removes the
element at the position $`i` names and gives it back, failing with
$`\mathsf{indexOutOfBounds}` when $`i` is negative or past the last
element. `concat`, which only an array has, moves the array out of its
place and gives an array of its elements followed by those of its
argument.
:::

:::readable MojoGrimoire.Interp.logicWith
*Definition: `and` and `or`.* `a and b`, or `a or b`, tests `a` and runs
`b` only when `a` does not decide; it gives the operand that decides,
which a struct's `__bool__` tests and `truthOf` tests otherwise,
and a temporary String, struct or list on the left is moved out when it decides
and destroyed when it does not, as the evaluation section says. If the
left operand decides, temporary origins that would have been made in
`b` have no value to destroy. The evaluator passes its own functions for
evaluating an operand, reading one at once, calling a getter or a
function, destroying values and evaluating `b`.
:::

:::readable MojoGrimoire.Interp.gathered
*Definition: `xs` for a parameter `*xs`.* It is a value that holds the location of
each argument, and a reference to it. The arguments stay where they are.
The copy that `T(copy=x)` makes is taken out of the place that held it, with no move.
:::

```pins
MojoGrimoire.Interp.Written 8470012635026874434

MojoGrimoire.Interp.writtenArgs 3631523229910734593

MojoGrimoire.Interp.writtenTemps 17880175170658154806

MojoGrimoire.Interp.Written.value 12968925437488313329

MojoGrimoire.Interp.Result.read 11173268804495183915

MojoGrimoire.Interp.explicitBuiltinCopy 14136170622777912716

MojoGrimoire.Interp.Made 13073804950842764741

MojoGrimoire.Interp.madeBy 10537991006059979376

MojoGrimoire.Interp.dropMade 11015394109906807040

MojoGrimoire.Interp.declareWith 6750625197386908161

MojoGrimoire.Interp.discardWith 17086231650201002710

MojoGrimoire.Interp.discardDeclWith 6243142015456426031

MojoGrimoire.Interp.Result.owned 5976900713916902505

MojoGrimoire.Interp.asInt 537558140224353902

MojoGrimoire.Interp.asBool 3138541744479935456

MojoGrimoire.Interp.lookupVar 9046589251107712285

MojoGrimoire.Interp.fillTemp 11426014294557362254

MojoGrimoire.Interp.intElem 14874337496032384127

MojoGrimoire.Interp.testedResult 1940447237642308953

MojoGrimoire.Interp.copiedTest 12183279112445709472

MojoGrimoire.Interp.listMethodOn 10411014356890562563

MojoGrimoire.Interp.logicWith 6345511243982178346

MojoGrimoire.Interp.tempNumber 17033952621650161466

MojoGrimoire.Interp.fillOrder 13921814464266836030

MojoGrimoire.Interp.readRef 6042572235623915876

MojoGrimoire.Interp.placePart 6335671427953712727

MojoGrimoire.Interp.placeResult 13570228524168689106

MojoGrimoire.Interp.writtenParts 195276058102475744

MojoGrimoire.Interp.destroyerCall 11751669333857090009

MojoGrimoire.Interp.destroyWritten 12201921644101378011

MojoGrimoire.Interp.destroyWith 8347060745356049753

MojoGrimoire.Interp.CallTemps 3600644257054640845

MojoGrimoire.Interp.gathered 2372232875734496005

MojoGrimoire.Interp.diesFirst 7224232172576861726

MojoGrimoire.Interp.writtenLine 14066633002413094840

MojoGrimoire.Interp.Result.taken 4466060486530280310
```
