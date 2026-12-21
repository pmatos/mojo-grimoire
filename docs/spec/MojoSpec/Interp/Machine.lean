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
Two `Bool`s compare with `False` first. Strings compare by their
text. Arrays and lists compare lexicographically, element by element.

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
without a value starts as the blank of its type. A String has no destructor with an observable effect. Writing a
borrowed value as text leaves it in place.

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

:::readable MojoGrimoire.Interp.Binding MojoGrimoire.Interp.Env
*Definition: references and variables.* A reference is a location of the
store and a path to a part of its value. A variable names a reference, and
says whether the function owns the value there, and has a static type:
its declared type, its parameter's, or for a `ref` binding the type of
what it names. An explicit `ref` binding records that assignment goes
through an alias. The variables in scope are listed innermost first.
:::

:::readable MojoGrimoire.Interp.RunError MojoGrimoire.Interp.Result MojoGrimoire.Interp.Result.narrow MojoGrimoire.Interp.Signal
*Definition: how evaluation stops.* A run stops early when it runs out of
fuel, exceeds its call-depth budget, indexes a list out of bounds or
propagates an error out of `main`. In the last case, `raised` carries
the error message and the output up to the exit remains visible.
If evaluation reaches a value outside the subset, `outside` carries
the reason and evaluation stops with the output so far.
An ownership or type error stops the run with `stuck` and a description.
Reading a location after its value was moved out is an ownership error.
A call gives back a value, or a reference when its function has an origin.
A `return` carries it to the call, and a returned value narrows its integer
literals to their type. A `break` or a `continue` carries which it is to
the innermost loop, whose body it leaves (`exited`). An error raised by
the program carries its message to the nearest enclosing handler.
:::

:::readable MojoGrimoire.Interp.Machine MojoGrimoire.Interp.EvalM MojoGrimoire.Interp.fail MojoGrimoire.Interp.stuck
*Definition: the machine.* The machine holds the store, an array of values
indexed by location, the lines printed so far, and how many more levels
the function bodies under way may nest. It determines which structs
need no destruction on first use. Evaluation updates the machine and may
stop with a signal; the machine is kept when it does, so a failed run
still shows what it printed. While an error unwinds, it also records
the call whose callee raised it, and the values made for an operation
that never ran, which die once the parameters have died.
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

:::readable MojoGrimoire.Interp.missingPart MojoGrimoire.Interp.alloc MojoGrimoire.Interp.inspectRef MojoGrimoire.Interp.readValue MojoGrimoire.Interp.readRef MojoGrimoire.Interp.writeRef MojoGrimoire.Interp.emit
*Definition: the store.* A new location is added at the end of the store
and never reused. A reference names the part reached by its path. A read
of the whole value requires every part to be initialized. A list operation
that only needs the container, such as locating an index, may inspect it
without reading all its elements. Reading through an
alias after the value was moved or destroyed is stuck. Initialization and
scope cleanup may inspect a blank slot. Writing replaces its contents.
An invalid write to a list's `_len`, including one through an alias,
fails with an index out of bounds. A reference into the retained prefix
continues to name its element. A reference to a removed slot fails
with an index out of bounds when used.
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
and Strings by their text. The list values that hold arrays and lists
use lexicographic order. The first elements that differ
decide, and a list that is a prefix of the other comes first. A
comparison holds of two values in an order as its operator says: $`<`
when the first comes first, $`\le` unless it comes after, and $`==`
when neither comes first.
:::

:::readable MojoGrimoire.Interp.truthOf MojoGrimoire.Interp.asTruth
*Definition: truth values.* Under $`\texttt{\_\_bool\_\_}` a $`\mathsf{Bool}`
is itself. An $`\mathsf{Int}` and an
integer literal are true when they are nonzero. A String or a list is
true when it is nonempty. Any other value has no truth value here, and testing it is
stuck.
:::

:::readable MojoGrimoire.Interp.binary MojoGrimoire.Interp.unary MojoGrimoire.Interp.invertedValue (pin := MojoGrimoire.Core.wrap)
*Definition: arithmetic.* $`\mathsf{Int}` is 64-bit: an arithmetic operator
on two $`\mathsf{Int}`s computes its integer function, and the result is
wrapped into $`[-2^{63}, 2^{63})` (`wrap`). An arithmetic operator on two
integer literals gives their exact value, as an integer literal; when
either operand is an $`\mathsf{Int}`, both operands become $`\mathsf{Int}`s
first, and the result is wrapped.
A comparison of two integer literals is exact; when either operand is an
$`\mathsf{Int}`, both become $`\mathsf{Int}`s first. Comparisons give a
$`\mathsf{Bool}`, and also compare two $`\mathsf{Bool}`s,
$`\mathsf{False}` first, and two Strings, arrays or lists in their order.
Negation and inversion $`\sim v = -v - 1` are exact on integer literals
and wrap on $`\mathsf{Int}`. Inversion of a $`\mathsf{Bool}` negates it.
`not` negates the truth value of a built-in operand, and $`\mathsf{truth}`
gives it (`truthOf`). On a struct, `not` inverts what its test gives
(`invertedValue`). A struct's `__invert__` is a call.
:::

:::readable MojoGrimoire.Interp.fieldStep
*Length references.* A reference to a list's `_len` retains whether
its elements need destruction, including when that reference is passed
to a function. A struct's own field named `_len` follows its declaration.
:::

:::readable MojoGrimoire.Interp.placeTy MojoGrimoire.Interp.refTy (pin := MojoGrimoire.Check.indexedOf)
*Definition: static types.* The static type of a place follows from its
variable's type, through fields, list, range and array elements, and the element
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
their types, and $`\bot` for any other type, a trait among them, so
that its fields can be assigned one by one. The `self` of `__init__` starts as the struct
whose fields are the blanks of their types.
:::

:::readable MojoGrimoire.Interp.rangeList (pin := MojoGrimoire.Core.IntRange.foldr) (pin := MojoGrimoire.Core.IntBounds.fits) (pin := MojoGrimoire.Core.IntKind.bounds)
*Definition: a range's list.* The list holds the elements of the range
in order, one value wrapped to `Int` for each position starting at zero.
An integer from $`-2^{63}` through $`2^{63}-1` fits in `Int` unchanged.
When both bounds fit, every element between them fits as well.
The fuel $`f` left at the call bounds the list's length. A range of
more than $`f` elements stops the run with `outOfFuel` before the
list is built.
:::

```pins
MojoGrimoire.Core.wrap 5192640480932598721

MojoGrimoire.Interp.fieldStep 11473618764891578733

MojoGrimoire.Interp.missingPart 2376858291912903050

MojoGrimoire.Interp.Binding 17670309255747251872

MojoGrimoire.Interp.Env 1108066116343265789

MojoGrimoire.Interp.RunError 7341900037872861420

MojoGrimoire.Interp.Result 16336357655891057598

MojoGrimoire.Interp.Result.narrow 15232622200111818101

MojoGrimoire.Interp.Signal 6066199510551655387

MojoGrimoire.Interp.Machine 7978621886431644445

MojoGrimoire.Interp.EvalM 4061412990204625975

MojoGrimoire.Interp.fail 12130391834068226465

MojoGrimoire.Interp.stuck 16181531274969615001

MojoGrimoire.Interp.take 4719004307611133605

MojoGrimoire.Interp.destroyRef 3403145417195275125

MojoGrimoire.Interp.nested 10933846851093766703

MojoGrimoire.Interp.alloc 7518046542724005413

MojoGrimoire.Interp.inspectRef 5625021147320758108

MojoGrimoire.Interp.readValue 17881662484583122482

MojoGrimoire.Interp.readRef 6619592385193934337

MojoGrimoire.Interp.writeRef 815267810671260442

MojoGrimoire.Interp.emit 11830637028977060926

MojoGrimoire.Interp.outResult 9426034087132900715

MojoGrimoire.Interp.outResult_none 11501713605856227014

MojoGrimoire.Interp.Value.order 14566138980201560139

MojoGrimoire.Interp.Value.orderList 12970016925139765584

MojoGrimoire.Interp.ordered 5801649952603190874

MojoGrimoire.Interp.truthOf 11820036289292215472

MojoGrimoire.Interp.asTruth 966796576642970996

MojoGrimoire.Interp.binary 10795548046606183241

MojoGrimoire.Interp.unary 195847731887783590

MojoGrimoire.Interp.placeTy 15136248330832339330

MojoGrimoire.Interp.refTy 15207423427291767498

MojoGrimoire.Interp.exprReads 1895061575320736179

MojoGrimoire.Interp.placeReads 10486060659627843530

MojoGrimoire.Interp.readsAny 8620018072243258098

MojoGrimoire.Interp.aliasesSelf 6836791740008790970

MojoGrimoire.Interp.withAlias 2300611496470295526

MojoGrimoire.Interp.initStore 5585192122119690497

MojoGrimoire.Interp.initBody 3910774403073451446

MojoGrimoire.Interp.initReturns 4121112576169705496

MojoGrimoire.Interp.position 5814371000094742611

MojoGrimoire.Interp.blankOf 6324160298180827268

MojoGrimoire.Interp.emptyStruct 5379146982759204574

MojoGrimoire.Interp.rangeList 1198824301903802754

MojoGrimoire.Interp.invertedValue 6420659360499182777

MojoGrimoire.Check.indexedOf 8438167673047722948

MojoGrimoire.Core.IntRange.foldr 5779595200346373441

MojoGrimoire.Core.IntBounds.fits 6990494559881874258

MojoGrimoire.Core.IntKind.bounds 17871543328869035876
```
