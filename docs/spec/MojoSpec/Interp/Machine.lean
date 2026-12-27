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
A data race between two threads stops it with `dataRace`.
`exit(c)` stops the run with its code $`c`, which no handler catches. A program that
starts itself again stops this run of it (`restarted`).
A call gives back a value, or a reference when its function has an origin.
A `return` carries it to the call, and a returned value narrows its integer
literals to their type. A `break` or a `continue` carries which it is to
the innermost loop, whose body it leaves (`exited`). An error raised by
the program carries its value and its type to the nearest enclosing handler. An
operation of the library raises an `Error` with a text.
:::

:::readable MojoGrimoire.Interp.Wait MojoGrimoire.Interp.NewThread MojoGrimoire.Interp.Threads
*Definition: what a thread tells the others.* During its turn a thread can make
other threads, and at the end of the turn it can wait: for the end of another
thread, or for a time. It also pauses where it sets a mark or jumps to one, but
then goes on at once. The machine holds this until the turn is over, and how
many other threads have not ended. Once a second thread has been made, it also
holds who has used which place.
:::

:::readable MojoGrimoire.Interp.withRaces MojoGrimoire.Interp.noteAccess MojoGrimoire.Interp.noteReachable
*Rule: a data race stops the run.* The machine notes each use of a place that a
pointer leads to, once there has been more than one thread. When a use races
with an earlier one, the run stops with an error that names the place and the
two threads, or it writes this to the standard error output and goes on.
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

:::readable MojoGrimoire.Interp.take MojoGrimoire.Interp.keepsBytes MojoGrimoire.Interp.destroyRef
*Definition: taking a value.* Taking the value out of a reference reads it
and leaves its blank in its place. Destruction through a reference also
blanks the slot before running the destructor. Conditional cleanup skips
a wholly empty slot. An attempt to destroy a partly built struct is stuck.
In memory with addresses, the end of a struct with trivial destruction changes nothing: its
bytes stay, and memory that no store has filled needs no value to end.
So do those of a number, a field for example, that dies in a variable whose address is known: a pointer
made of that address still reads it.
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
alias after the value was moved or destroyed is stuck, and reading an element that a list
left without a value is not defined (`resizeUnset`). Initialization and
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

:::readable MojoGrimoire.Interp.literalTy
*Definition: the type of a literal's value.* A literal with no type given is an
array of its elements, with the type of the first.
:::

```pins
MojoGrimoire.Interp.literalTy 1348491207388983378

MojoGrimoire.Interp.fieldStep 4353495356950614110

MojoGrimoire.Interp.askSystem 6513038592813633786

MojoGrimoire.Interp.inMemory 12458038007385653799

MojoGrimoire.Interp.missingPart 5332382834375926416

MojoGrimoire.Interp.Binding 7813640023825317684

MojoGrimoire.Interp.Env 1085648136421704798

MojoGrimoire.Interp.RunError 407245455995430741

MojoGrimoire.Interp.Result 16336357655891057598

MojoGrimoire.Interp.Result.narrow 16811214166660982950

MojoGrimoire.Interp.Signal 10837634959156362051

MojoGrimoire.Interp.Machine 10555850146622067340

MojoGrimoire.Interp.EvalM 13063557343857447754

MojoGrimoire.Interp.fail 10951645282497482758

MojoGrimoire.Interp.stuck 9711754628633658391

MojoGrimoire.Interp.take 12202285743087399835

MojoGrimoire.Interp.destroyRef 10397199777522789977

MojoGrimoire.Interp.nested 5144075156208119610

MojoGrimoire.Interp.alloc 17796966571878691924

MojoGrimoire.Interp.inspectRef 14503181641922980833

MojoGrimoire.Interp.readValue 2893684512621514445

MojoGrimoire.Interp.readRef 6042572235623915876

MojoGrimoire.Interp.writeRef 5435485091120822318

MojoGrimoire.Interp.emit 17375040445110312388

MojoGrimoire.Interp.outResult 11251467116978943046

MojoGrimoire.Interp.outResult_none 2140381578488619135

MojoGrimoire.Interp.placeTy 17413908678805692029

MojoGrimoire.Interp.refTy 6055230962092550891

MojoGrimoire.Interp.position 14771360391199187128

MojoGrimoire.Interp.blankOf 14598276399350855506

MojoGrimoire.Interp.emptyStruct 10036315414028829846

MojoGrimoire.Check.indexedOf 3384130234233135905

MojoGrimoire.Interp.onSystem 9815218724376934251

MojoGrimoire.Interp.raiseText 10636439389747042117

MojoGrimoire.Interp.StepM 2952041507264651794

MojoGrimoire.Interp.goneAt 10112762572135303879

MojoGrimoire.Interp.keepsBytes 5673478252607676673

MojoGrimoire.Interp.noteArray 5066616175964640631

MojoGrimoire.Interp.allocAs 10484290742642879799

MojoGrimoire.Interp.Wait 8648348684385320444

MojoGrimoire.Interp.NewThread 4888078752101906461

MojoGrimoire.Interp.Threads 5255768951551084959

MojoGrimoire.Interp.withRaces 16118289469132838867

MojoGrimoire.Interp.noteAccess 7405910054634981945

MojoGrimoire.Interp.noteReachable 687474358758659008
```
