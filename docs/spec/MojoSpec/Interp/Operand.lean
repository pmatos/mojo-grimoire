import VersoManual
import MojoGrimoire.Interp.Operand
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Interp.Operand`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Operands and arguments: readable blocks" =>

:::moduleDocs
:::

The arguments and operands of the evaluator: what a call receives, what
evaluation finds of an operand before it reads it once every operand of
its operation is evaluated, the order in which an operation reads its
operands and a call reads its arguments, and the binding of a function's
parameters to its arguments.

An operand that is a place passed by value, or a call that returns a
reference, is only located when it is evaluated: as in Mojo, it is read
once every operand has been evaluated, so a call among the later operands
may change it first. A literal is located the same way: its elements are
evaluated in order, but it is built only once every operand of its
operation is evaluated, so its element places are read then and stay live
until then. An element subscript read late is called with the operation's
getters, in operand order. A transfer
`p^` is located when it is evaluated and moves the place only when its
operation reads it, after every literal and place of the operation is
read. A subscript `p[i]` of a struct that declares `__getitem__` and
`__setitem__`, which inference makes a call of the getter, is an operand
of its own kind: Mojo locates its receiver and evaluates its index in
order, but calls the getter only when it reads the operand
(`MojoGrimoire.Check.lateGetter`), before it reads the operation's other
operands. A place copied into a `var` parameter is copied in the same pass
(`Operand.copyRank`). So is one copied into a struct field of a
`@fieldwise_init` construction (`fieldRank`), unless the field's struct is
register-passable and needs no destruction
(`MojoGrimoire.Check.copiedField`): in `gv(x[0], x)` the getter runs before `x` is
copied, and in `vg(x, x[0])` after it. An operator that calls the
reflected method of its right operand, such as `__radd__`, evaluates its
operands left to right, but reads the right one first in each pass
(`loadFirst`). The operand of a unary operator, and those of `and` and
`or`, are read at once. A value used by value, such as an `Int`, a
`Bool` or a `TrivialRegisterPassable` struct, passed to a `read`
parameter is passed by value: Mojo copies it.

:::readable MojoGrimoire.Interp.Arg MojoGrimoire.Interp.shownWhole MojoGrimoire.Interp.bindParams
*Definition: arguments.* A call receives each argument as a place, passed
by reference to a `read`, `mut`, `ref` or `out` parameter; as a value,
moved or copied into a `var` parameter, which the callee owns, or copied
into a `read` parameter of type $`\mathsf{Int}` or $`\mathsf{Bool}`; or
as a temporary stored in a location that the caller owns, or, for a
subscript read late passed `mut`, an element of an $`\mathsf{Int}`
included, as such a temporary together with how it is stored back and
the temporaries its index holds, which die once it is stored back. A borrowing parameter and the caller's cleanup refer to that
same location. Once cleanup takes its value, reading through a reference
to it is stuck.
The callee binds each parameter to its argument. A transferred argument
to a `var` parameter named in the result origin keeps its location, which
the callee owns and empties at exit. An ordinary by-value argument gets
a fresh location. A borrowed place must hold a value when the call binds
it. An `out` parameter may receive empty storage to initialize. A list literal
given to a parameter that takes a view is bound to a view of the whole list
(`shownWhole`).
:::

:::readable MojoGrimoire.Interp.Operand MojoGrimoire.Interp.Pending MojoGrimoire.Interp.Operand.ofResult MojoGrimoire.Interp.standingOperand
*Definition: operands read late.* An operand that is a place passed by
value, or the reference that a call returns, is first only located; it is read once every operand of its
operation has been evaluated, as Mojo does. A literal operand is a
literal whose elements are evaluated but that is built only then, so its
element places are read then and the places it destroys die once it is
built, but among the elements of a literal that is a value where it
stands it is built at once; a transfer is a place that is located but
moved only then, after every other operand is read. A place whose copy is
the last use of a variable is copied in its turn, and the variable dies
right after that. A call's arguments
wait in the same way: those passed by value are read when the call is
made, a copy into a `var` parameter is marked as one, and a literal, or
a place that a transfer moves, waits for the call's arguments to be read.
A value used by value, such as an $`\mathsf{Int}`, passed to a `read`
parameter is passed by value. A subscript of a struct that declares
`__getitem__` and `__setitem__` is an operand of its own: its receiver is
located and its index evaluated in order, and its getter is called, with
the drops that the destruction of values gave it, when it is read. So is
a marked element of an $`\mathsf{Int}`: its base is located and its index
evaluated in order, and its index is read, the element read and its drops
made when it is read. A base that is itself an element of an
$`\mathsf{Int}` is read late too, before the index. A subscript read late
passed `mut` waits as one: its turn comes with the plain places, and it
gives a temporary that is stored back once the call is done. A
pending argument read into a temporary is passed to a borrowing
parameter. For a scalar literal `[e]`, the caller copies the loaded value
of `e` into that temporary. A named temporary occupies the hidden slot
that the destruction of values gave it.
:::

:::readable MojoGrimoire.Interp.lateCall MojoGrimoire.Interp.lateTemp
*Definition: the getter of an operand.* An operand that is a subscript
read late is a call of its getter, wrapped or not with the drops that
the destruction of values gave it, and, when it is a temporary origin
argument, with the hidden variable that its getter fills (`lateTemp`):
the getter, its arguments and those drops. A list literal that is one fills its
hidden variable late in the same way. The hidden variable of a
temporary is peeled off, so that the getter is read, and fills it, when
the operand is read.
Preparing each argument preserves its evaluation order. For an owned
argument, a place, a literal (wrapped with the drops its build makes or
not) and a transfer are located, and a late getter stays pending. Any other argument yields its result directly in
the argument evaluator's frame. A returned reference becomes a located
operand, and a value becomes an immediate operand. Both stay marked for
copying at the usual load point. An owned argument is copied when the
arguments are loaded, and so is a literal, which is built then, the
drops around a wrapped one waiting for that build, and a transfer, which
moves then. Passing a value by reference gives it a
temporary slot. A borrowed integer literal receives its copy after the
remaining arguments have been evaluated.
:::

:::readable MojoGrimoire.Interp.Operand.undropped MojoGrimoire.Interp.Operand.undroppedAll MojoGrimoire.Interp.Pending.undropped MojoGrimoire.Interp.Pending.undroppedAll MojoGrimoire.Interp.lateSetter MojoGrimoire.Interp.Operand.temps MojoGrimoire.Interp.Pending.tempsAll
*Definition: a subscript read late passed `mut`.* Its index is read twice:
once when its getter is called, then again when its temporary is stored
back, so what the index and the getter last use dies only at the second
read; the first reads the operand with none of its drops, at any depth,
and keeps the temporaries of its arguments, which the second read takes
as places and which die once the temporary is stored back
(`Operand.temps`).
The setter of its struct stores the temporary back, unless its getter
returns a reference through a `mut` or `ref` `self`, whose element the
call changes as it is.
:::

:::readable MojoGrimoire.Interp.lateElem MojoGrimoire.Interp.lateOperand MojoGrimoire.Interp.lastCopy
*Definition: an element of an $`\mathsf{Int}` read late.* An operand that
is a marked element `q[i]`, wrapped with its drops and perhaps named as a
temporary, whose base `q` is an $`\mathsf{Int}` in the types of the
variables, is read late: the base, the index and the drops. An operand
read late is such an element, a subscript read late, or a place, or a call
that returns a reference, whose copy is the last use of the variables that
hold what it reads. Those die right after the copy, or at once when the
operand is a value already. A field that moves into a temporary is read late too.
:::

:::readable MojoGrimoire.Interp.literalValue MojoGrimoire.Interp.Operand.held
*Rule: the elements of a literal move into it.* The elements of a list or
array literal are read in order: a place is copied, and a variable at its
last use moves. A place written `x^` is read after all of these, without a
move. Then each element moves into the literal, the first one first,
wherever the literal stands: in a declaration, an argument or another
literal. A value goes into an optional one as into a `var` parameter: a variable
at its last use moves there once.
:::

:::readable MojoGrimoire.Interp.standing
*Rule: a place that the call makes.* A `var` parameter takes a variable given at its last use as it
is. One that stands for an argument of `*xs`, and any one in a call through a value of a function type, gets a
place that the call makes instead. The variable is moved there, which runs its move initializer, in its turn
among the copies. `x^` is moved as before, and so is an argument for `**k`.
:::

:::readable MojoGrimoire.Interp.Operand.literalRank MojoGrimoire.Interp.Operand.rank MojoGrimoire.Interp.Operand.copyRank MojoGrimoire.Interp.literalValues MojoGrimoire.Interp.Pending.rank MojoGrimoire.Interp.fieldRank MojoGrimoire.Interp.loadFirst MojoGrimoire.Interp.GetterCall MojoGrimoire.Interp.stageWith MojoGrimoire.Interp.loadPair
*Definition: reading the operands.* An operation's operands are read in
three rounds, each in order, after the subscripts read late that a `ref` parameter
takes, whose values need a temporary. The first has the subscripts read late,
whose getters Mojo calls then, the literals, which are built then, and
the copies into `var` parameters and into the struct fields of a
`@fieldwise_init` construction that `copiedField` selects, with the fields
that move into a temporary there. In a tuple, a variable at its last use is read
in this round too. The second has the other operands, and
the third the places that transfers move. In a call of a reflected
operator each round starts with the right operand. So in `f([a], w[i])` the literal
is built before the getter of `w` is called, and in `f(w[i], [a])` after
it. The two operands of an operator are read in the same rounds, but a
literal on the left is built after the getter of a subscript read late on
the right, or after an element of an $`\mathsf{Int}` read late there
(`loadPair`): `[x.n, 8] == x[0]` compares with the `x.n` that the getter
leaves. So is a literal of one $`\mathsf{Int}`, although its element is its
operand: `[r[k]] + n[z[k]]` calls the getter of `z` before that of `r`. A getter called in the first round leaves what it
returns to be read in the second, in its turn among the other operands
(`stageWith`): in `w[0] + w[0]`, where each call of the getter changes `w` and
returns a reference into it, both getters are called before either
reference is read, so both operands read the second change.
:::

:::readable MojoGrimoire.Interp.assignedOperand
*Definition: the value of a subscript assignment.* In `q[i] = [...]` the
index is evaluated first, then the literal is evaluated and built, as the
value of a declaration is. Only then is anything in the index read.
:::

```pins
MojoGrimoire.Interp.Arg 6246624517509629269

MojoGrimoire.Interp.shownWhole 16052479079928775034

MojoGrimoire.Interp.bindParams 8797842158218834451

MojoGrimoire.Interp.Operand 7220914961636652429

MojoGrimoire.Interp.Pending 14153987021310908201

MojoGrimoire.Interp.Operand.ofResult 6681673147529165411

MojoGrimoire.Interp.lateCall 10611120651383344152

MojoGrimoire.Interp.Operand.rank 4078627100033154730

MojoGrimoire.Interp.Pending.rank 230140648491070271

MojoGrimoire.Interp.fieldRank 12277360991147111377

MojoGrimoire.Interp.loadFirst 8882186767925067777

MojoGrimoire.Interp.Operand.literalRank 8947369204564870480

MojoGrimoire.Interp.literalValues 1621032993678331239

MojoGrimoire.Interp.literalValue 5151228256660999875

MojoGrimoire.Interp.lateTemp 12632038853814890599

MojoGrimoire.Interp.standingOperand 15125957185206819825

MojoGrimoire.Interp.loadPair 17741373176376583754

MojoGrimoire.Interp.assignedOperand 1720073646247544817

MojoGrimoire.Interp.Operand.copyRank 5739894401559734254

MojoGrimoire.Interp.GetterCall 2968628103046119367

MojoGrimoire.Interp.stageWith 13543286844493631451

MojoGrimoire.Interp.lateElem 13799822972210058925

MojoGrimoire.Interp.lateOperand 3105825158230254110

MojoGrimoire.Interp.Operand.undropped 14097802032006310437

MojoGrimoire.Interp.Operand.undroppedAll 4280818636541037679

MojoGrimoire.Interp.Pending.undropped 16916433153443293670

MojoGrimoire.Interp.Pending.undroppedAll 6138477048029335101

MojoGrimoire.Interp.lateSetter 12974404298157190419

MojoGrimoire.Interp.Operand.temps 7576016641820500657

MojoGrimoire.Interp.Pending.tempsAll 17713790711331197888

MojoGrimoire.Interp.lastCopy 16541210224732760579

MojoGrimoire.Interp.standing 14524306334997497065

MojoGrimoire.Interp.Operand.held 4988903688235939211
```
