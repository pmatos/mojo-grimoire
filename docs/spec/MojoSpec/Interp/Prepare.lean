import VersoManual
import MojoGrimoire.Interp.Prepare
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable block of the section that renders
`MojoGrimoire.Interp.Prepare` (ADR-2026-11-15-2030). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Preparing call arguments: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Interp.indexedRef MojoGrimoire.Interp.Result.location MojoGrimoire.Interp.placePart (pin := MojoGrimoire.Interp.Result.read)
*An indexed place.* A list or array index locates the element at
that position. The one lane of an `Int` shares its location. A range
subscript gives an integer value. In `r[i][0]`, the range is located
before evaluating `i` and read after it. The resulting integer is
fixed before its lane index is evaluated. A reference to that lane
requires a temporary. A call at the root of a place runs once when
that operand is reached. Its reference keeps its location, and a
value supplied as a place receives fresh storage.
:::

:::readable MojoGrimoire.Interp.inPlace MojoGrimoire.Interp.callParams MojoGrimoire.Interp.methodParams MojoGrimoire.Interp.receiverPending
*Rule: a transfer into a `var` origin.* When the result names a `var`
parameter and its argument is a transfer, argument preparation passes
the existing place. Other arguments follow their ordinary conventions.
A method takes the first input of its signature as receiver, even
after a leading `out` result. It prepares the receiver separately by
the same transfer rule.
The receiver is copied for `var self` or `deinit self` when it is
not transferred, loaded if it is passed by value, and otherwise borrowed.
:::

:::readable MojoGrimoire.Interp.baseResult MojoGrimoire.Interp.intElemBase MojoGrimoire.Interp.loadElem MojoGrimoire.Interp.storeElem MojoGrimoire.Interp.storeInto MojoGrimoire.Interp.loadMutLate MojoGrimoire.Interp.loadArgWith MojoGrimoire.Interp.backsIn MojoGrimoire.Interp.writesBack
*Definition: loading a pending operand.* An element of an
$`\mathsf{Int}` read late reads its base, its index, destroys the values due before
its getter reads, reads the element at that index of its base, which
checks the index, then destroys the values due after it. Its base is the
place located, or, when that place is itself an element of an
$`\mathsf{Int}`, `q[j]`, an element read late too, whose index `j` is read
then (`intElemBase`): in `[n[z[k]][0]] + bump(k)` the getter of `z` runs
after `bump`. A subscript read late passed `mut` reads its index and the
element, or calls its getter with no drops, into a temporary; once the
call is done the temporary is stored back into the element, once its
index is read again, or by the setter, which the getter's receiver and
index, read again, take (`loadMutLate`), with the temporary last, which
the setter's call destroys, or moves into a `var` value. An element whose
base is itself such an element is stored into the base's own temporary,
read again once the element's index is, and what the element's index
last uses dies then, before the base is stored back in its turn
(`storeElem`). A getter with no setter passes the reference it returns. A
call that stores a temporary back so destroys what it last uses before
the store, even at the top of a statement, whether it calls a function, a
method, an initializer or a value (`backsIn`, `writesBack`). A store into a place writes the new value, then
destroys the old one (`storeInto`). A pending
argument gives, once loaded, its value, the reference or the temporary
that its getter returns, a temporary that holds the value of a literal or
of a borrowed operand, or the value moved out of a transferred place.
:::

:::readable MojoGrimoire.Interp.plainIndex MojoGrimoire.Interp.plainIndices MojoGrimoire.Interp.byRef MojoGrimoire.Interp.refIndices MojoGrimoire.Interp.byRefIndices
*Definition: an index changed through its place.* An index of a late
getter passed `mut`, which the setter takes `mut`, is passed by
reference when it is a plain place: a variable, a field of one, an
element of a list indexed by a literal or a variable, or what a getter
that returns a reference gives from such places (`plainIndex`). The
setter then changes that place itself. Any other index is a value built
for the call, and the setter changes only that copy.
:::

:::readable MojoGrimoire.Interp.prepareArg
*Definition: preparing an argument.* Preparing each argument preserves
its evaluation order. For an owned or `deinit` argument, a place is
located, a late getter stays pending, and a transfer `p^` waits as
`move p`, and so does a variable moved out at its last use. Any other argument yields its result directly in the argument
evaluator's frame. A returned reference becomes a located operand, and a
value becomes an immediate operand. Both stay marked for copying at the
usual load point. Such an argument is copied, or its transfer moved, when
the arguments are loaded. A `read`, `ref` or `mut` argument that is a transfer borrows
its place, located at once. A subscript read late passed `mut`, the
element of an $`\mathsf{Int}` included, waits for its turn with the
plain places; the base of such an element that is itself an element of
an $`\mathsf{Int}` is read late too (`intElemBase`). A subscript read late that is a temporary
origin argument is read when the arguments are loaded, and its value fills
its hidden variable, whose place is passed.
Passing a value by reference gives it a temporary slot. A literal argument that the explicit form wrapped with
the drops its build makes stays a pending literal: its elements are
located, and the literal is built, and those places dropped, when the
arguments are loaded. A borrowed integer literal receives its copy after
the remaining arguments have been evaluated.
:::

:::readable MojoGrimoire.Interp.intElemAt MojoGrimoire.Interp.intElemArg MojoGrimoire.Interp.intElemArg_eq_pure MojoGrimoire.Interp.intElemArg_var
*Definition: the element of an $`\mathsf{Int}` as an argument.* A place
through the element of an `Int`, `k[i]`, prepared as the location of its
base, holds no memory location of its own: passed `ref` it is copied into
an immutable temporary. A marked element passed `ref` is read late
instead: its index is read, and its value copied into the immutable
temporary, when the arguments are loaded; passed `mut`, it is a temporary
read late that is stored back. An argument that is no such place, and a
variable, are left as they are.
:::

:::readable MojoGrimoire.Interp.prepareCallArg
*Definition: an argument built in its turn.* An argument that its callee
takes in its turn and builds into a value of its own, a literal or a
subscript read late passed `ref` as an index, is read as soon as it is
prepared: its getters run then, before the arguments after it are
evaluated, and the call takes the value it gives, or, from a getter that
returns a reference, that reference. Only a setter, or an argument passed
`ref`, is taken in its turn, and with no argument before it nothing needs
to die. When the preparation
of an argument raises, what the arguments before it made dies, the last
one first, before the error goes on: in `d3(1, mkd(2), mkint(k * 100))`,
where `mkint` raises, the value of `mkd(2)` dies first.
:::

:::readable MojoGrimoire.Interp.seqMethodCall MojoGrimoire.Interp.readMethodArg MojoGrimoire.Interp.seqMethodValue
*Definition: a comparison method called by name.* A call of one of a
sequence's six comparison methods is recognised from the method's name and
the receiver's type, an array or a list. Its operand is read as a `read`
parameter reads it: a transfer $`p\hat{}` borrows $`p`, and any other
expression is evaluated to a value. The receiver is read once the operand
is, and the two are compared. The receiver's evaluation and the operand's
are supplied by the caller.
:::

```pins
MojoGrimoire.Interp.receiverPending 9819312265049685343

MojoGrimoire.Interp.methodParams 4519200665531163818

MojoGrimoire.Interp.callParams 5302248982974667824

MojoGrimoire.Interp.inPlace 4724891439204805953

MojoGrimoire.Interp.prepareArg 3669364575129541082

MojoGrimoire.Interp.intElemAt 4055512142263914522

MojoGrimoire.Interp.intElemArg 9129824945957384920

MojoGrimoire.Interp.intElemArg_eq_pure 88143194971746327

MojoGrimoire.Interp.intElemArg_var 13850770513778929785

MojoGrimoire.Interp.seqMethodCall 14402794501396129422

MojoGrimoire.Interp.readMethodArg 17267423928797190947

MojoGrimoire.Interp.seqMethodValue 7751113127428188423

MojoGrimoire.Interp.indexedRef 10610137245394960339

MojoGrimoire.Interp.placePart 11611937876996807550

MojoGrimoire.Interp.Result.location 10963503869726161875

MojoGrimoire.Interp.Result.read 5244229365969528984

MojoGrimoire.Interp.loadElem 16306994027414688695

MojoGrimoire.Interp.loadArgWith 5333523744044915216

MojoGrimoire.Interp.baseResult 11375430904158694889

MojoGrimoire.Interp.intElemBase 3007555701161768866

MojoGrimoire.Interp.storeInto 12785595210009943803

MojoGrimoire.Interp.loadMutLate 4527111167115590994

MojoGrimoire.Interp.storeElem 6615844232790906601

MojoGrimoire.Interp.writesBack 10160008477655376700

MojoGrimoire.Interp.backsIn 10653665839766216984

MojoGrimoire.Interp.prepareCallArg 18245501173650188373

MojoGrimoire.Interp.plainIndex 8795471373144129460

MojoGrimoire.Interp.plainIndices 6450169897866841334

MojoGrimoire.Interp.byRef 9445699286068275862

MojoGrimoire.Interp.refIndices 4532349180914789107

MojoGrimoire.Interp.byRefIndices 7474554307578909238
```
