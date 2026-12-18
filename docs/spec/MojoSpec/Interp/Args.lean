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
for values and places, the indices of an assigned place, evaluated before
its value, and `and` and `or`.

:::readable MojoGrimoire.Interp.Result.read (pin := MojoGrimoire.Interp.readRef)
*Definition: the value of a result.* A call's result gives its value, or
the value its reference points to. Reading a list for its length or to
locate an element need not read all its elements.
:::


:::readable MojoGrimoire.Interp.explicitBuiltinCopy
A built-in `copy` method with no arguments denotes an explicit copy of
its receiver. The receiver's type resolves the method before the
receiver is evaluated. A struct's declared `copy` method runs its own
body.
:::



:::readable MojoGrimoire.Interp.Made MojoGrimoire.Interp.tempNumber MojoGrimoire.Interp.fillOrder MojoGrimoire.Interp.madeBy MojoGrimoire.Interp.dropMade
*Definition: what a call makes.* Once a call returns, and its caller has
destroyed the values that die before them, the call first writes back the
temporaries that the elements of an $`\mathsf{Int}` passed `mut` were
copied into, the last argument first, and the values it made die the last
made first, as Mojo does. They are its temporary
arguments, made as its arguments are evaluated, in order; the hidden
variables of the temporary origin arguments made in its arguments that die
there, each filled as its argument is evaluated, before the
argument's own temporary; and the temporaries of its subscripts read late,
made after all of these, when their getters are called. The hidden
variables are taken in the order their numbers give, the order they are
filled (`fillOrder`). So
`g(S(1), b[2], S(3))` with `b[2]` read late destroys `b[2]`'s temporary,
then `S(3)`, then `S(1)`.
:::

:::readable MojoGrimoire.Interp.writeBacks MojoGrimoire.Interp.dropMade_eq
*Definition: writing a temporary back.* Once a call returns, the temporary
that an element of an $`\mathsf{Int}` passed `mut` was copied into is
stored into the $`\mathsf{Int}` its argument located, the last such
argument first, as Mojo does. So dropping what a call made, when no
argument is such a temporary, is destroying it with nothing written back.
:::

:::readable MojoGrimoire.Interp.writeBacks_eq_pure
A list of arguments none of which is the temporary of an element of an
$`\mathsf{Int}` writes nothing back.
:::

:::readable MojoGrimoire.Interp.writtenParts MojoGrimoire.Interp.declareWith MojoGrimoire.Interp.discardWith MojoGrimoire.Interp.discardDeclWith (pin := MojoGrimoire.Interp.placePart) (pin := MojoGrimoire.Interp.placeResult)
*Definition: four statements.* `print` evaluates its operands in order,
then reads them in the rounds above, and writes the line of their values
narrowed to their type, and of its string literals as they are, separated
by spaces. The String constructor reads the same writable operands
with the same timing and joins their text with no separator.
$`\_ = e` resolves a place with all its indices. This preserves
the effects of each index without requiring a reference to a computed
integer. For any other expression it evaluates $`e` and destroys
the value it gives. A returned reference belongs to its owner.
A declaration of $`x`
binds $`x` to a new cell that holds the value of its initializer, or the
blank of its type. The typed discard $`\_ : t = e` runs as $`\_ = e`, with
a literal built as in a declaration, and $`\_ : t` runs nothing.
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
variable, which must still be blank, and passed as its place (`fillTemp`).
:::

:::readable MojoGrimoire.Interp.locatedDrops MojoGrimoire.Interp.mapTarget MojoGrimoire.Interp.locatedDrops_self
*Definition: the place an assigned value replaces.* The value of an
assignment may destroy the place it is assigned to before it builds the new
value there. Its indices were evaluated already, so those drops name the
places the evaluated indices give, not the expressions written for them
(`locatedDrops`): the index of `l[i] = f(7)` is evaluated once. Only the
value's own drops change; those of its operands keep their places.
:::

:::readable MojoGrimoire.Interp.intElem MojoGrimoire.Interp.fixIndices MojoGrimoire.Interp.assignTo
*Definition: the indices of an assigned place.* Assignment through a
`ref` binding requires the part of the referent that it writes, up to the
first subscript, to be live before evaluation of the new value begins;
another part of the referent may have died already. This also applies
to a list's length when the list is reached through an alias. An initializer can
then replace that value in place.
Assignment into the element of an $`\mathsf{Int}` keeps the order of `__setitem__`'s
arguments: the $`\mathsf{Int}` is located and the calls in the index run
first, then the value is evaluated, and the setter reads its operands from
the right, the value before the index, each pass in turn (`loadFirst`). So
in `n[z[k]] = k` the getter of `z` changes $`k` before $`k` is read, and
in `n[z[k]] = r[k]` the getter of `r` runs first. A getter there that
returns a reference is called in its turn and read with the plain operands:
in `n[z[q.a]] = q[0]`, where the getter of `z` changes `q.a`, the value is
`q.a` as `z` left it. A literal of one
$`\mathsf{Int}` assigned is built as it is evaluated. Into any other place, the indices are evaluated first,
outermost first, each replaced by its value, as Mojo does before
it evaluates the value. Once each index is evaluated, the element
it names is located, so that an index out of bounds stops the run where
Mojo's does, before any later index is evaluated. The element
is located again once the value is evaluated, in the list as the value
left it (Appendix A). A value that builds its result there destroys the old
element between the two, at the place the evaluated indices name
(`locatedDrops`). The evaluator passes its own functions for locating a
place, evaluating and reading an operand, evaluating the value, and
calling a getter (`assignTo`). The value initializes the place where it stands, so it
builds the literals among its elements in their turn.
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

```pins
MojoGrimoire.Interp.Result.read 5244229365969528984

MojoGrimoire.Interp.explicitBuiltinCopy 9208634152778050213

MojoGrimoire.Interp.Made 13073804950842764741

MojoGrimoire.Interp.madeBy 169630042303379133

MojoGrimoire.Interp.dropMade 13094975269983878488

MojoGrimoire.Interp.writeBacks 6505799733501921051

MojoGrimoire.Interp.dropMade_eq 10905765895368348995

MojoGrimoire.Interp.writeBacks_eq_pure 97137220968781352

MojoGrimoire.Interp.declareWith 12240146041192731514

MojoGrimoire.Interp.discardWith 4365430262028165106

MojoGrimoire.Interp.discardDeclWith 121536540803847564

MojoGrimoire.Interp.Result.owned 14008639374166575957

MojoGrimoire.Interp.asInt 16404248425125625035

MojoGrimoire.Interp.asBool 8388465836745754242

MojoGrimoire.Interp.lookupVar 8435818687206724036

MojoGrimoire.Interp.fillTemp 15124896967112799364

MojoGrimoire.Interp.locatedDrops 9225640725688347956

MojoGrimoire.Interp.mapTarget 4807235052358666665

MojoGrimoire.Interp.locatedDrops_self 495791246421750440

MojoGrimoire.Interp.intElem 221867546038141424

MojoGrimoire.Interp.fixIndices 13516257504658726969

MojoGrimoire.Interp.assignTo 8982437328873867367

MojoGrimoire.Interp.testedResult 5543794586588491712

MojoGrimoire.Interp.copiedTest 11492609385923160208

MojoGrimoire.Interp.listMethodOn 17706680664330809607

MojoGrimoire.Interp.logicWith 6853254155324463865

MojoGrimoire.Interp.tempNumber 10798074635257308341

MojoGrimoire.Interp.fillOrder 12179612013247539754

MojoGrimoire.Interp.readRef 6619592385193934337

MojoGrimoire.Interp.placePart 11611937876996807550

MojoGrimoire.Interp.placeResult 4799282669864729407

MojoGrimoire.Interp.writtenParts 9329643915389637248
```
