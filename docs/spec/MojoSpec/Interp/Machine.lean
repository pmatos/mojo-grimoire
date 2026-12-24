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

Calls nest no deeper than the run allows. A recursion too deep stops the
run with `outOfFuel`, a defined result. Each step of
evaluation that lasts while the steps inside it run, a
function body, a statement, an expression, the arguments of a call or a
value being destroyed, takes levels for as long as it runs, some steps
more than others, so that the levels taken are those of the
steps under way. The machine
holds the levels left (`nested`), and a run that would need more stops.

:::readable MojoGrimoire.Interp.Binding MojoGrimoire.Interp.Env
*Definition: references and variables.* A reference is a location of the
store and a path to a part of its value. A variable names a reference, and
says whether the function owns the value there, and has a static type:
its declared type, its parameter's, or for a `ref` binding the type of
what it names. An explicit `ref` binding records that assignment goes
through an alias. The variables in scope are listed innermost first.
:::

:::readable MojoGrimoire.Interp.RunError MojoGrimoire.Interp.Result MojoGrimoire.Interp.Result.narrow MojoGrimoire.Interp.Signal MojoGrimoire.Interp.raiseText
*Definition: how evaluation stops.* A run stops early when it runs out of
fuel, exceeds its call-depth budget, indexes a list out of bounds, raises
an integer to a negative power or
propagates an error out of `main`. In the last case, `raised` carries
the error message and the output up to the exit remains visible.
If evaluation reaches a value outside the subset, `outside` carries
the reason and evaluation stops with the output so far.
An ownership or type error stops the run with `stuck` and a description.
Reading a location after its value was moved out is an ownership error.
A program that uses an address where there is no value stops with `noValueAt`.
`exit(c)` stops the run with its code $`c`, which no handler catches.
A call gives back a value, or a reference when its function has an origin.
A `return` carries it to the call, and a returned value narrows its integer
literals to their type. A `break` or a `continue` carries which it is to
the innermost loop, whose body it leaves (`exited`). An error raised by
the program carries its value and its type to the nearest enclosing handler. An
operation of the library raises an `Error` with a text.
:::

:::readable MojoGrimoire.Interp.Machine MojoGrimoire.Interp.EvalM MojoGrimoire.Interp.StepM MojoGrimoire.Interp.fail MojoGrimoire.Interp.stuck
*Definition: the machine.* The machine holds the store, an array of values
indexed by location, the lines printed so far, and how many more levels
the function bodies under way may nest. It determines which structs
need no destruction on first use. Evaluation updates the machine and may
stop with a signal; the machine is kept when it does, so a failed run
still shows what it printed. While an error unwinds, it also records
the call whose callee raised it, and the values made for an operation
that never ran, which die once the parameters have died. It holds what
surrounds the run, or nothing for code that runs at compile time.
Evaluation can pause between two of its steps (`MojoGrimoire.Interp.Pausing`);
a step that only reads or changes the machine cannot.
:::

:::readable MojoGrimoire.Interp.askSystem MojoGrimoire.Interp.onSystem
*Definition: using the surroundings.* An operation on the surroundings updates
them and gives its result, or an error that the evaluation goes on with. At
compile time there are none, and the operation fails. A function
of C also keeps the number of the error as that of its last one.
:::

:::readable MojoGrimoire.Interp.take MojoGrimoire.Interp.destroyRef
*Definition: taking a value.* Taking the value out of a reference reads it
and leaves its blank in its place. Destruction through a reference also
blanks the slot before running the destructor. Conditional cleanup skips
a wholly empty slot. An attempt to destroy a partly built struct is stuck.
:::

:::readable MojoGrimoire.Interp.nested
*Definition: the depth of calls.* Each step of evaluation that lasts while
the steps inside it run, a function body, a statement, an expression, the arguments
of a call, a place being located or a value being destroyed, takes
levels of the depth of calls when it begins and gives them back when it
ends: one, or more for some steps. A `while` takes its
levels once, however many times it iterates, and a block takes none for
running its statements in turn. A `return` gives back the levels of
the steps it leaves where its body catches it. The machine holds the
levels left, and taking more than are left stops the run with
`outOfFuel`, so that a recursion too deep ends with a defined result.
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

:::readable MojoGrimoire.Interp.noteArray MojoGrimoire.Interp.allocAs MojoGrimoire.Interp.inMemory MojoGrimoire.Interp.goneAt
*Definition: locations with an address.* A location that holds a list or an array remembers
the type of its elements, which gives them their size. A pointer that was made
of an address can lead to a location whose value is gone. A read there stops the
program with `noValueAt`. A read of memory from `alloc` that holds no value
stops the program too.
:::

:::readable MojoGrimoire.Interp.outResult MojoGrimoire.Interp.outResult_none
*Definition: the result of an `out` parameter.* A call of a function or
of a method with an `out` parameter other than `self` returns the value
that the binding of that parameter holds once the body is done, which moves
out of it. A function without one returns what its body
returns.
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

:::readable MojoGrimoire.Interp.rangeList (pin := MojoGrimoire.Core.IntRange.foldr) (pin := MojoGrimoire.Core.IntBounds.fits) (pin := MojoGrimoire.Core.IntKind.bounds) (pin := MojoGrimoire.Interp.integerValue)
*Definition: a range's list.* The list holds the elements of the range
in order, one value wrapped to the integer type of the elements for each
position starting at zero. For example, an integer from $`-2^{63}` through $`2^{63}-1` fits in `Int` unchanged.
When both bounds fit, every element between them fits as well.
The fuel $`f` left at the call bounds the list's length. A range of
more than $`f` elements stops the run with `outOfFuel` before the
list is built.
:::

```pins
MojoGrimoire.Interp.fieldStep 4353495356950614110

MojoGrimoire.Interp.askSystem 6513038592813633786

MojoGrimoire.Interp.inMemory 12458038007385653799

MojoGrimoire.Interp.missingPart 5332382834375926416

MojoGrimoire.Interp.Binding 7813640023825317684

MojoGrimoire.Interp.Env 1085648136421704798

MojoGrimoire.Interp.RunError 5334069288022902668

MojoGrimoire.Interp.Result 16336357655891057598

MojoGrimoire.Interp.Result.narrow 16811214166660982950

MojoGrimoire.Interp.Signal 7356458663213822517

MojoGrimoire.Interp.Machine 16787142309571963303

MojoGrimoire.Interp.EvalM 13063557343857447754

MojoGrimoire.Interp.fail 10951645282497482758

MojoGrimoire.Interp.stuck 9711754628633658391

MojoGrimoire.Interp.take 12202285743087399835

MojoGrimoire.Interp.destroyRef 14317075027503483088

MojoGrimoire.Interp.nested 5144075156208119610

MojoGrimoire.Interp.alloc 17796966571878691924

MojoGrimoire.Interp.inspectRef 14503181641922980833

MojoGrimoire.Interp.readValue 15278186962442461951

MojoGrimoire.Interp.readRef 18164520490268408107

MojoGrimoire.Interp.writeRef 11913427139792628977

MojoGrimoire.Interp.emit 17375040445110312388

MojoGrimoire.Interp.outResult 11251467116978943046

MojoGrimoire.Interp.outResult_none 2140381578488619135

MojoGrimoire.Interp.placeTy 17413908678805692029

MojoGrimoire.Interp.refTy 6055230962092550891

MojoGrimoire.Interp.exprReads 12076707384647537151

MojoGrimoire.Interp.placeReads 554245609884433782

MojoGrimoire.Interp.readsAny 10226923949572923717

MojoGrimoire.Interp.aliasesSelf 3220960680334672516

MojoGrimoire.Interp.withAlias 10940032791314979786

MojoGrimoire.Interp.initStore 1185054837451533738

MojoGrimoire.Interp.initBody 3119434447164599529

MojoGrimoire.Interp.initReturns 15461342034378033787

MojoGrimoire.Interp.position 14771360391199187128

MojoGrimoire.Interp.blankOf 13177936306613485544

MojoGrimoire.Interp.emptyStruct 10036315414028829846

MojoGrimoire.Interp.rangeList 9076256450522438015

MojoGrimoire.Check.indexedOf 3384130234233135905

MojoGrimoire.Core.IntRange.foldr 14825081109389698918

MojoGrimoire.Core.IntBounds.fits 15832075025491128436

MojoGrimoire.Core.IntKind.bounds 14769557542867983223

MojoGrimoire.Interp.integerValue 11109169796499269420

MojoGrimoire.Interp.onSystem 9815218724376934251

MojoGrimoire.Interp.raiseText 10636439389747042117

MojoGrimoire.Interp.StepM 2952041507264651794

MojoGrimoire.Interp.noteArray 5066616175964640631

MojoGrimoire.Interp.allocAs 10484290742642879799

MojoGrimoire.Interp.goneAt 10112762572135303879
```
