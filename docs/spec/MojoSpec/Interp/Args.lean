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

:::moduleDocs (fingerprint := "11938655850090678694")
:::

The arguments and operands of the evaluator (`MojoGrimoire.Interp.Eval`):
what a call receives, what evaluation finds of an operand before it
reads it, once every operand of its operation is evaluated, the
binding of a function's parameters to its arguments, the indices of
an assigned place, evaluated before its value, the line that `print`
writes, what `_ = e` evaluates, the order in which the values that a call
made die, and `and` and `or`.

An operand that is a place passed by value, or a call that returns a
reference, is only located when it is evaluated: as in Mojo, it is read
once every operand has been evaluated, so a call among the later operands
may change it first. A subscript `p[i]` of a struct that declares
`__getitem__` and `__setitem__`, which inference makes a call of the
getter, is an operand of its own kind: Mojo locates its receiver
and evaluates its index in order, but calls the getter only when it
reads the operand (`MojoGrimoire.Check.lateGetter`), before it reads the
operation's other operands, but after it copies the arguments of `var`
parameters (`loadFirst`). The operand of a unary operator, and those of
`and` and `or`, are read at once. A value used by value, such as an `Int`,
a `Bool` or a `TrivialRegisterPassable` struct, passed to a `read`
parameter is passed by value: Mojo copies it.

:::readable MojoGrimoire.Interp.Arg MojoGrimoire.Interp.bindParams (fingerprint := "16119890007198957972")
*Definition: arguments.* A call receives each argument as a place, passed
by reference to a `read`, `mut`, `ref` or `out` parameter; as a value,
moved or copied into a `var` parameter, which the callee owns, or copied
into a `read` parameter of type $`\mathsf{Int}` or $`\mathsf{Bool}`; or
as a temporary stored in a location that the caller owns. A borrowing
parameter and the caller's cleanup refer to that same location. Once
cleanup takes its value, reading through a reference to it is stuck.
The callee binds each parameter to its argument, using a fresh location
for each by-value parameter. A borrowed place must hold a value when
the call binds it. An `out` parameter may receive empty storage to
initialize.
:::

:::readable MojoGrimoire.Interp.Operand MojoGrimoire.Interp.Pending MojoGrimoire.Interp.Operand.ofResult (fingerprint := "7630623805292097744")
*Definition: operands read late.* An operand that is a place passed by
value, or the reference that a call returns, is first only located; it is read once every operand of its
operation has been evaluated, as Mojo does. A call's arguments wait in
the same way: those passed by value are read when the call is made, and
a copy into a `var` parameter is marked as one. A value used by value,
such as an $`\mathsf{Int}`, passed to a `read` parameter is passed by
value. A subscript of a struct that declares `__getitem__`
and `__setitem__` is an operand of its own: its receiver is located and
its index evaluated in order, and its getter is called, with the drops
that the destruction of values gave it, when it is read. A pending argument read
into a temporary is passed to a borrowing parameter. A literal `[e]` of type `Int` has the value of `e`. When passed by
reference, the caller copies the loaded value into that temporary.
A named temporary occupies the hidden slot that the destruction of values gave it.
:::

:::readable MojoGrimoire.Interp.explicitBuiltinCopy (fingerprint := "10879202541065907391")
A built-in `copy` method with no arguments denotes an explicit copy of
its receiver. The receiver's type resolves the method before the
receiver is evaluated. A struct's declared `copy` method runs its own
body.
:::

:::readable MojoGrimoire.Interp.lateCall MojoGrimoire.Interp.prepareArg (fingerprint := "3865943232206992026")
*Definition: the getter of an operand.* An operand that is a subscript
read late is a call of its getter, wrapped or not with the drops that
the destruction of values gave it (`lateGetter`): the getter, its arguments and
those drops.
Preparing each argument preserves its evaluation order. For an owned
argument, a place is located and a late getter stays pending. Any other
argument yields its result directly in the argument evaluator's frame.
A returned reference becomes a located operand, and a value becomes an
immediate operand. Both stay marked for copying at the usual load point. An owned argument
is copied when the arguments are loaded. Passing a value by reference
gives it a temporary slot. A borrowed integer literal receives its copy
after the remaining arguments have been evaluated.
:::

:::readable MojoGrimoire.Interp.Result.read MojoGrimoire.Interp.Operand.rank MojoGrimoire.Interp.Pending.rank MojoGrimoire.Interp.fieldRank MojoGrimoire.Interp.loadFirst (fingerprint := "14132267464486569096")
*Definition: reading the operands.* A call's result gives its value, or
the value its reference points to. An operation's operands are read in
three rounds, each in order: the copies into `var` parameters, and into
struct fields of a `@fieldwise_init` construction, then the subscripts
read late, whose getters Mojo calls then, then the other operands.
:::

:::readable MojoGrimoire.Interp.Made MojoGrimoire.Interp.madeBy MojoGrimoire.Interp.dropMade (fingerprint := "6111682900801821138")
*Definition: what a call makes.* Once a call returns, and its caller has
destroyed the values that die before them, the values it made die
the last made first, as Mojo does. They are its temporary
arguments, made as its arguments are evaluated, in order; the hidden
variables of the temporary origin arguments made in its arguments that die
there, each filled as its argument is evaluated, before the
argument's own temporary; and the temporaries of its subscripts read late,
made after all of these, when their getters are called. So
`g(S(1), b[2], S(3))` with `b[2]` read late destroys `b[2]`'s temporary,
then `S(3)`, then `S(1)`.
:::

:::readable MojoGrimoire.Interp.printLine MojoGrimoire.Interp.discardWith (fingerprint := "13689336554556876588")
*Definition: two statements.* `print` evaluates its operands in order,
then reads them in the rounds above, and writes the line of their values,
and of its string literals as they are, separated by spaces.
$`\_ = e` only locates $`e` when it is a place; otherwise it evaluates
$`e`, and destroys the value it gives, but not a reference that a call
returns, whose value its owner still holds. The evaluator passes
both its own functions for these steps.
:::

:::readable MojoGrimoire.Interp.Result.owned (fingerprint := "14008639374166575957")
*Definition: the result a caller owns.* A call that returns a value gives
it to its caller; one that returns a reference gives nothing the caller
owns.
:::

:::readable MojoGrimoire.Interp.asInt MojoGrimoire.Interp.asBool MojoGrimoire.Interp.lookupVar MojoGrimoire.Interp.fillTemp (fingerprint := "5815407661366860597")
*Definition: helpers.* An index is an $`\mathsf{Int}`, a condition a
$`\mathsf{Bool}`, and a variable is looked up in scope; anything else is
stuck. A temporary that the destruction of values names is moved into its hidden
variable, which must still be blank, and passed as its place (`fillTemp`).
:::

:::readable MojoGrimoire.Interp.intElem MojoGrimoire.Interp.fixIndices MojoGrimoire.Interp.assignTo (fingerprint := "10901096077665675501")
*Definition: the indices of an assigned place.* Assignment through a
`ref` binding requires a live referent before evaluation of the new
value begins. An initializer can then replace that value in place.
Assignment into the element of an $`\mathsf{Int}` keeps the order of `__setitem__`'s
arguments. Into any other place, the indices are evaluated first,
outermost first, each replaced by its value, as Mojo does before
it evaluates the value. Once each index is evaluated, the element
it names is located, so that an index out of bounds stops the run where
Mojo's does, before any later index is evaluated. The element
is located again once the value is evaluated, in the list as the value
left it (Appendix A). The evaluator passes its own functions for locating a
place, evaluating and reading an operand, and evaluating the value
(`assignTo`).
:::

:::readable MojoGrimoire.Interp.testedResult (fingerprint := "5158347424236021499")
*Definition: a tested operand.* $`\mathsf{not}` and $`\mathsf{truth}`
test what their operand gives: a reference is read in place, and a
temporary value is destroyed once it is tested, before the result is
used.
:::

:::readable MojoGrimoire.Interp.copiedTest (fingerprint := "18126999313800057970")
*Definition: a copied test.* A test of a struct operand that inference
made, a call of a `__bool__` whose `self` is `var`, gives `self` a copy
of its operand when it is the left operand of `and` or `or`, as Mojo does, since that operand may be the result; a temporary operand
is destroyed once it is copied, before `__bool__` runs.
:::

:::readable MojoGrimoire.Interp.listMethodOn (fingerprint := "2246012712133874417")
*Definition: the methods of a list.* `append` adds a value at the end of a
list. `pop()` removes the last element and gives it back, failing with
$`\mathsf{indexOutOfBounds}` on an empty list, and `pop(i)` removes the
element at the position $`i` names and gives it back, failing with
$`\mathsf{indexOutOfBounds}` when $`i` is negative or past the last
element.
:::

:::readable MojoGrimoire.Interp.rangeOf (fingerprint := "10106392327484325366")
*Definition: the list of a range.* The standard library's `range` reads
its $`\mathsf{Int}`s by value and gives the list `rangeList` builds from
them, with the call's fuel: the end alone counts from 0, and the step is
1 unless a third argument gives it.
:::

:::readable MojoGrimoire.Interp.logicWith (fingerprint := "6032702494695273574")
*Definition: `and` and `or`.* `a and b`, or `a or b`, tests `a` and runs
`b` only when `a` does not decide; it gives the operand that decides,
which a struct's `__bool__` tests and `truthOf` tests otherwise,
and a temporary struct or list on the left is moved out when it decides
and destroyed when it does not, as the evaluation section says. If the
left operand decides, temporary origins that would have been made in
`b` have no value to destroy. The evaluator passes its own functions for
evaluating an operand, calling a getter or a function,
destroying values and evaluating `b`.
:::
