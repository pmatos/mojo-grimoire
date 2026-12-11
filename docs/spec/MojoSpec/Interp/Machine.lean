import VersoManual
import MojoGrimoire.Interp.Machine
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Interp.Machine`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "The machine: readable blocks" =>

:::moduleDocs
:::

The machine that runs a program: a store of locations, the lines printed so
far, and the ways a run can stop early.

Every variable lives at a location of the store. A reference is a location
with a path to a part of its value, so that a `read`, `mut` or `ref`
argument and a `ref` binding name the very place they were given, and a
change through them is a change to that place. Locations are never reused.

`Int` is Mojo's 64-bit signed integer: arithmetic on `Int`s wraps around,
`//` rounds toward negative infinity and `%` takes the sign of the divisor,
as in Mojo. Both give 0 for a zero divisor, as Mojo's standard library
defines them. An expression made only of integer literals keeps its exact
value and narrows to 64 bits when it becomes an `Int`.
Two `Bool`s compare with `False` first, and two arrays or two lists
lexicographically, element by element.

The evaluator (`MojoGrimoire.Interp.Eval`) destroys values as follows.
A value is destroyed where the destruction of values put a `drop` or a `withDrops`, when
an assignment replaces it, after its call for a temporary passed to a
borrowing parameter that the destruction of values does not name (`Expr.temp`), once
the values that the call's `withDrops` destroys early are destroyed, when a
call's result is not used, when `len` or `List[u](e)` has read a list
that is neither a place nor a returned reference, and when a function
returns, for every value it still owns. `p^.m(…)` with `var self` takes
the value out of `p`. Destroying a struct
runs its `__deinit__`, whose explicit body destroys its fields, or else
destroys its fields in order, and a list its elements. A value that holds
nothing, a blank included, is skipped by conditional cleanup; a struct partly built is never
destroyed, since validation rejects a program that would (Appendix A). A
value taken out of a place leaves its blank there, and a variable declared
without a value starts as the blank of its type. A value that `print`
writes holds only `Int`s and `Bool`s, so it needs nothing.

Calls nest no deeper than the run allows. Execution runs a
Mojo call on the native stack of its own executable, and so would a
recursion deep enough overflow that stack and crash the executable: the
human ruled on 2026-11-30 to cap the depth of calls below that limit, so
that such a run stops with `outOfFuel`, a defined result. Each step of
evaluation that holds the native stack while the steps inside it run, a
function body, a statement, an expression, the arguments of a call or a
value being destroyed, takes levels for as long as it runs, more for a
step that holds more stack, so that the levels taken are those of the
steps under way, as the native stack holds frames for each. The machine
holds the levels left (`nested`), and a run that would need more stops.

:::readable MojoGrimoire.Interp.Ref MojoGrimoire.Interp.Binding MojoGrimoire.Interp.Env
*Definition: references and variables.* A reference is a location of the
store and a path to a part of its value. A variable names a reference, and
says whether the function owns the value there, and has a static type:
its declared type, its parameter's, or for a `ref` binding the type of
what it names. An explicit `ref` binding records that assignment goes
through an alias. The variables in scope are listed innermost first.
:::

:::readable MojoGrimoire.Interp.RunError MojoGrimoire.Interp.Result MojoGrimoire.Interp.Result.narrow MojoGrimoire.Interp.Signal
*Definition: how evaluation stops.* A run stops early when it runs out of
fuel, exceeds its call-depth budget, or indexes a list out of bounds.
An ownership or type error stops the run with `stuck` and a description.
Reading a location after its value was moved out is an ownership error.
A call gives back a value, or a reference when its function has an origin.
A `return` carries it to the call, and a returned value narrows its integer
literals to their type. A `break` or a `continue` carries which it is to
the innermost loop, whose body it leaves (`exited`).
:::

:::readable MojoGrimoire.Interp.Machine MojoGrimoire.Interp.EvalM MojoGrimoire.Interp.fail MojoGrimoire.Interp.stuck
*Definition: the machine.* The machine holds the store, an array of values
indexed by location, the lines printed so far, and how many more levels
the function bodies under way may nest. Evaluation updates it, and may
stop with a signal; the machine is kept when it does, so a failed run
still shows what it printed.
:::

:::readable MojoGrimoire.Interp.take MojoGrimoire.Interp.destroyRef
*Definition: taking a value.* Taking the value out of a reference reads it
and leaves its blank in its place. Destruction through a reference also
blanks the slot before running the destructor. Conditional cleanup skips
a wholly empty slot. An attempt to destroy a partly built struct is stuck.
:::

:::readable MojoGrimoire.Interp.nested
*Definition: the depth of calls.* Execution runs a call on the
native stack of its executable, which holds a frame for each step of
evaluation under way. Each step that holds the stack while the steps
inside it run, a function body, a statement, an expression, the arguments
of a call, a place being located or a value being destroyed, takes
levels of the depth of calls when it begins and gives them back when it
ends: one, or more for a step that holds more stack. A `while` takes its
levels once, however many times it iterates, and a block takes none for
running its statements in turn, as neither holds the stack for them. A `return` gives back the levels of
the steps it leaves where its body catches it. The machine holds the
levels left, and taking more than are left stops the run with
`outOfFuel`, so that a recursion too deep for the native stack ends with a
defined result. The human ruled on 2026-11-30 to cap the depth of calls so.
:::

:::readable MojoGrimoire.Interp.alloc MojoGrimoire.Interp.inspectRef MojoGrimoire.Interp.readValue MojoGrimoire.Interp.readRef MojoGrimoire.Interp.writeRef MojoGrimoire.Interp.emit
*Definition: the store.* A new location is added at the end of the store
and never reused. A reference names the part reached by its path. A read
of the whole value requires every part to be initialized. A list operation
that only needs the container, such as locating an index, may inspect it
without reading all its elements. Reading through an
alias after the value was moved or destroyed is stuck. Initialization and
scope cleanup may inspect a blank slot. Writing replaces its contents.
Adding and writing change the store in place, so a run that adds $`n`
locations takes time linear in $`n`. `emit` adds a printed line.
:::

:::readable MojoGrimoire.Interp.outResult MojoGrimoire.Interp.outResult_none
*Definition: the result of an `out` parameter.* A call of a function or
of a method with an `out` parameter other than `self` returns the value
that the binding of that parameter holds once the body is done: the
location the caller passed. A function without one returns what its body
returns.
:::

:::readable MojoGrimoire.Interp.Value.order MojoGrimoire.Interp.Value.orderList MojoGrimoire.Interp.ordered
*Definition: the order of array and list elements.* $`\mathsf{Int}`s
are ordered by value, $`\mathsf{Bool}`s with $`\mathsf{False}` first,
and list values, which hold arrays and lists, lexicographically: the first elements that differ
decide, and a list that is a prefix of the other comes first. A
comparison holds of two values in an order as its operator says: $`<`
when the first comes first, $`\le` unless it comes after, and $`==`
when neither comes first.
:::

:::readable MojoGrimoire.Interp.truthOf MojoGrimoire.Interp.asTruth
*Definition: truth values.* The $`\texttt{\_\_bool\_\_}` that the model gives
a value tests it: a $`\mathsf{Bool}` is itself, an $`\mathsf{Int}` and an
integer literal are true when they are not zero, and a list when it is
not empty. Any other value has no truth value here, and testing it is
stuck.
:::

:::readable MojoGrimoire.Interp.binary MojoGrimoire.Interp.unary MojoGrimoire.Interp.invertedValue
*Definition: arithmetic.* $`\mathsf{Int}` is 64-bit: an arithmetic operator
on two $`\mathsf{Int}`s computes its integer function, and the result is
wrapped into $`[-2^{63}, 2^{63})` (`wrap`). An arithmetic operator on two
integer literals gives their exact value, as an integer literal; when
either operand is an $`\mathsf{Int}`, both operands become $`\mathsf{Int}`s
first, and the result is wrapped.
A comparison of two integer literals is exact; when either operand is an
$`\mathsf{Int}`, both become $`\mathsf{Int}`s first. Comparisons give a
$`\mathsf{Bool}`, and also compare two $`\mathsf{Bool}`s,
$`\mathsf{False}` first, and two arrays or two lists, in their order.
Negation of an integer literal is exact, and of an $`\mathsf{Int}` wraps;
`not` negates the truth value of its operand, and $`\mathsf{truth}` gives
it (`truthOf`). $`\sim v` of an $`\mathsf{Int}` is $`-v - 1`, wrapped,
and $`\mathsf{not}` of what a struct's test gives is that or the negation
of its $`\mathsf{Bool}` (`invertedValue`); a struct's `__invert__` is a
call.
:::

:::readable MojoGrimoire.Interp.placeTy MojoGrimoire.Interp.refTy
*Definition: static types.* The static type of a place follows from its
variable's type, through fields, list and array elements, and the element
of an $`\mathsf{Int}`, which is the $`\mathsf{Int}`; that of a
reference is the type of the place or the result of the call it names.
So execution tells whether a place is an $`\mathsf{Int}` whatever
its lists hold.
:::

:::readable MojoGrimoire.Interp.exprReads MojoGrimoire.Interp.placeReads MojoGrimoire.Interp.readsAny MojoGrimoire.Interp.aliasesSelf MojoGrimoire.Interp.withAlias MojoGrimoire.Interp.initStore MojoGrimoire.Interp.initBody MojoGrimoire.Interp.initReturns
*Rule: an initializer's returns.* In an initializer, `return e` initializes
`self` with the value of $`e`. When $`e` reads `self`, directly or through
a reference that a `ref` binding aliases it with, $`e` is evaluated first,
so that it sees the value `self` held, and the old value of `self` is then
destroyed before $`e`'s value becomes `self`; otherwise the old value of
`self` is destroyed first, and then $`e` is evaluated. A bare `return`
leaves `self` as it is. Execution runs the initializer's body with each
such `return` made so.
:::

:::readable MojoGrimoire.Interp.position MojoGrimoire.Interp.blankOf MojoGrimoire.Interp.emptyStruct
*Definition: indices and blanks.* An index into a list of length
$`l` names position $`i` when $`0 \le i < l`; any other index, a negative
one included, stops the run, since Mojo's `List` does not count from the
end. A variable declared without a value starts as the blank of its type:
for a struct type with fields, the struct whose fields are the blanks of
their types, and $`\bot` for any other type, so that its fields can be
assigned one by one. The `self` of `__init__` starts as the struct
whose fields are the blanks of their types.
:::

:::readable MojoGrimoire.Interp.rangeLength MojoGrimoire.Interp.rangeElems MojoGrimoire.Interp.rangeList
*Definition: a range's list.* $`\mathsf{range}(a, b, s)` holds the
$`\mathsf{Int}`s $`a + k s`, for $`k = 0, 1, \ldots`, that come before
$`b` in the direction of $`s`: those below $`b` when $`s > 0`, those above
it when $`s < 0`, and none when $`s = 0`. Each lies between $`a` and $`b`,
so none wraps around, and the list is the one that unbounded arithmetic
gives (Appendix A); `rangeElems` builds it from its last element to its
first. The fuel $`f` left at the call bounds the list's length, as it
bounds the depth of evaluation: a range of more than $`f` elements stops
the run with `outOfFuel` before the list is built.
:::

```pins
MojoGrimoire.Interp.Ref 10512971760788017639

MojoGrimoire.Interp.Binding 17670309255747251872

MojoGrimoire.Interp.Env 1108066116343265789

MojoGrimoire.Interp.RunError 8542374552144886492

MojoGrimoire.Interp.Result 16336357655891057598

MojoGrimoire.Interp.Result.narrow 15232622200111818101

MojoGrimoire.Interp.Signal 16630050918769702277

MojoGrimoire.Interp.Machine 5731084466091675894

MojoGrimoire.Interp.EvalM 4061412990204625975

MojoGrimoire.Interp.fail 12130391834068226465

MojoGrimoire.Interp.stuck 16181531274969615001

MojoGrimoire.Interp.take 4719004307611133605

MojoGrimoire.Interp.destroyRef 3403145417195275125

MojoGrimoire.Interp.nested 5234039720460722982

MojoGrimoire.Interp.alloc 12375715428599461629

MojoGrimoire.Interp.inspectRef 6521481833319660088

MojoGrimoire.Interp.readValue 17881662484583122482

MojoGrimoire.Interp.readRef 11237170103162880964

MojoGrimoire.Interp.writeRef 13694635683534810629

MojoGrimoire.Interp.emit 13986619106687111930

MojoGrimoire.Interp.outResult 9426034087132900715

MojoGrimoire.Interp.outResult_none 11501713605856227014

MojoGrimoire.Interp.Value.order 14771950841775983622

MojoGrimoire.Interp.Value.orderList 12970016925139765584

MojoGrimoire.Interp.ordered 5801649952603190874

MojoGrimoire.Interp.truthOf 608356241978866548

MojoGrimoire.Interp.asTruth 4365823344829355595

MojoGrimoire.Interp.binary 11369049754180248098

MojoGrimoire.Interp.unary 1515273466261787153

MojoGrimoire.Interp.placeTy 8964272062942594710

MojoGrimoire.Interp.refTy 17968061100260044934

MojoGrimoire.Interp.exprReads 5982640679428708307

MojoGrimoire.Interp.placeReads 18080913126322721202

MojoGrimoire.Interp.readsAny 8620018072243258098

MojoGrimoire.Interp.aliasesSelf 6836791740008790970

MojoGrimoire.Interp.withAlias 2300611496470295526

MojoGrimoire.Interp.initStore 5585192122119690497

MojoGrimoire.Interp.initBody 5035135528106751825

MojoGrimoire.Interp.initReturns 14024678682495953450

MojoGrimoire.Interp.position 5814371000094742611

MojoGrimoire.Interp.blankOf 5657167341263129778

MojoGrimoire.Interp.emptyStruct 5379146982759204574

MojoGrimoire.Interp.rangeLength 4954452177519017732

MojoGrimoire.Interp.rangeElems 8100103355587854343

MojoGrimoire.Interp.rangeList 6568246667861725407

MojoGrimoire.Interp.invertedValue 6420659360499182777
```
