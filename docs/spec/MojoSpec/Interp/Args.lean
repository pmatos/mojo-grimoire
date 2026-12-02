import VersoManual
import MojoGrimoire.Interp.Args
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Interp.Args`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Arguments and operands: readable blocks" =>

:::moduleDocs (fingerprint := "11408698789328170754")
:::

:::readable MojoGrimoire.Interp.Arg MojoGrimoire.Interp.bindParams (fingerprint := "12042878878789727990")
*Definition: arguments.* A call receives each argument as a place, passed
by reference to a `read`, `mut`, `ref` or `out` parameter; as a value,
moved or copied into a `var` parameter, which the callee owns, or copied
into a `read` parameter of type $`\mathsf{Int}` or $`\mathsf{Bool}`; or
as a temporary, a value passed to a borrowing parameter, which the caller
destroys after the call. The callee's parameters are bound to them, each
value at a new location, with the parameter's type.
:::

:::readable MojoGrimoire.Interp.Operand MojoGrimoire.Interp.Pending (fingerprint := "5901650723640142160")
*Definition: operands read late.* An operand that is a place passed by
value, or the reference that a call returns, is first only located; it is read once every operand of its
operation has been evaluated, as Mojo does. A call's arguments wait in
the same way: those passed by value are read when the call is made, and
a copy into a `var` parameter is marked as one. An
$`\mathsf{Int}` or a $`\mathsf{Bool}` passed to a `read` parameter is
passed by value. A subscript of a struct that declares `__getitem__`
and `__setitem__` is an operand of its own: its receiver is located and
its index evaluated in order, and its getter is called, with the drops
that elaboration gave it, when it is read (#191). A pending argument read
into a temporary is passed to a borrowing parameter.
:::

:::readable MojoGrimoire.Interp.lateCall (fingerprint := "4631013085758888223")
*Definition: the getter of an operand.* An operand that is a subscript
read late is a call of its getter, wrapped or not with the drops that
elaboration gave it (`lateGetter`, #191): the getter, its arguments and
those drops.
:::

:::readable MojoGrimoire.Interp.Result.read MojoGrimoire.Interp.Operand.rank MojoGrimoire.Interp.Pending.rank MojoGrimoire.Interp.fieldRank MojoGrimoire.Interp.loadFirst (fingerprint := "14971224186506572500")
*Definition: reading the operands.* A call's result gives its value, or
the value its reference points to. An operation's operands are read in
three rounds, each in order: the copies into `var` parameters, and into
struct fields of a `@fieldwise_init` construction, then the subscripts
read late, whose getters Mojo calls then, then the other operands (#191).
:::

:::readable MojoGrimoire.Interp.Made MojoGrimoire.Interp.madeBy MojoGrimoire.Interp.dropMade (fingerprint := "14682311823373294044")
*Definition: what a call makes.* Once a call returns, and its caller has
destroyed the values that die before them (#407), the values it made die
the last made first, as the compiler does (#199). They are its temporary
arguments, made as its arguments are evaluated, in order; the hidden
variables of the temporary origin arguments made in its arguments that die
there (#80), each filled as its argument is evaluated, before the
argument's own temporary; and the temporaries of its subscripts read late,
made after all of these, when their getters are called (#191). So
`g(S(1), b[2], S(3))` with `b[2]` read late destroys `b[2]`'s temporary,
then `S(3)`, then `S(1)`.
:::

:::readable MojoGrimoire.Interp.printLine MojoGrimoire.Interp.discardWith (fingerprint := "13689336554556876588")
*Definition: two statements.* `print` evaluates its operands in order,
then reads them in the rounds above, and writes the line of their values,
and of its string literals as they are, separated by spaces.
$`\_ = e` only locates $`e` when it is a place; otherwise it evaluates
$`e`, and destroys the value it gives, but not a reference that a call
returns, whose value its owner still holds (#250). The evaluator passes
both its own functions for these steps.
:::

:::readable MojoGrimoire.Interp.Result.owned (fingerprint := "14008639374166575957")
*Definition: the result a caller owns.* A call that returns a value gives
it to its caller; one that returns a reference gives nothing the caller
owns.
:::

:::readable MojoGrimoire.Interp.asInt MojoGrimoire.Interp.asBool MojoGrimoire.Interp.lookupVar MojoGrimoire.Interp.fillTemp (fingerprint := "13236083021892317545")
*Definition: helpers.* An index is an $`\mathsf{Int}`, a condition a
$`\mathsf{Bool}`, and a variable is looked up in scope; anything else is
stuck. A temporary that elaboration names is moved into its hidden
variable, which must still be blank, and passed as its place (`fillTemp`).
:::

:::readable MojoGrimoire.Interp.intElem MojoGrimoire.Interp.fixIndices MojoGrimoire.Interp.assignTo (fingerprint := "13810693314141899785")
*Definition: the indices of an assigned place.* An assignment into the
element of an $`\mathsf{Int}` keeps the order of `__setitem__`'s
arguments (#127). Into any other place, the indices are evaluated first,
outermost first, each replaced by its value, as the compiler does before
it evaluates the value (#205). Once each index is evaluated, the element
it names is located, so that an index out of bounds stops the run where
the compiler's does, before any later index is evaluated. The element
is located again once the value is evaluated, in the list as the value
left it (D-0002). The evaluator passes its own functions for locating a
place, evaluating and reading an operand, and evaluating the value
(`assignTo`).
:::

:::readable MojoGrimoire.Interp.testedResult (fingerprint := "13106137029994831850")
*Definition: a tested operand.* $`\mathsf{not}` and $`\mathsf{truth}`
test what their operand gives: a reference is read in place, and a
temporary value is destroyed once it is tested, before the result is
used (#187).
:::

:::readable MojoGrimoire.Interp.copiedTest (fingerprint := "18126999313800057970")
*Definition: a copied test.* A test of a struct operand that inference
made, a call of a `__bool__` whose `self` is `var`, gives `self` a copy
of its operand when it is the left operand of `and` or `or`, as the
compiler does, since that operand may be the result; a temporary operand
is destroyed once it is copied, before `__bool__` runs.
:::

:::readable MojoGrimoire.Interp.listMethodOn (fingerprint := "12144069704936305932")
*Definition: the methods of a list.* `append` adds a value at the end of a
list. `pop()` removes the last element and gives it back, failing with
$`\mathsf{indexOutOfBounds}` on an empty list, and `pop(i)` removes the
element at the position $`i` names and gives it back, failing with
$`\mathsf{indexOutOfBounds}` when $`i` is negative or past the last
element.
:::

:::readable MojoGrimoire.Interp.rangeOf (fingerprint := "14567767655669818897")
*Definition: the list of a range.* The standard library's `range` reads
its $`\mathsf{Int}`s by value and gives the list `rangeList` builds from
them, with the call's fuel: the end alone counts from 0, and the step is
1 unless a third argument gives it (#121).
:::

:::readable MojoGrimoire.Interp.logicWith (fingerprint := "348912959187704752")
*Definition: `and` and `or`.* `a and b`, or `a or b`, tests `a` and runs
`b` only when `a` does not decide; it gives the operand that decides,
which a struct's `__bool__` tests and `truthOf` tests otherwise (#187),
and a temporary struct or list on the left is moved out when it decides
and destroyed when it does not, as the evaluation section says. The evaluator passes its own
functions for evaluating an operand, calling a getter or a function,
destroying values and evaluating `b`.
:::
