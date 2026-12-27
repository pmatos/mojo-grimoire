import VersoManual
import MojoGrimoire.Elab.LastMoves
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Elab.LastMoves`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Moves at a last use: readable blocks" =>

:::moduleDocs
:::

A variable given to a destination that owns it, such as a `var`
parameter, a `var` binding, an assignment, an element of a list literal or
a field of a `@fieldwise_init` initializer, would be copied, and when that
copy is its last use would die right after it. It is moved instead: the
destination takes the value, no copy is made, and the variable's
destructor does not run. So with
```
struct T(ImplicitlyCopyable, RegisterPassable):
    var n: Int
    def __deinit__(deinit self):
        print("del", self.n)

def fv(var a: T):
    print("in", a.n)

def main():
    var x = T(1)
    fv(x)
```

`main` prints `in 1` and `del 1` once, for $`a`. Had $`T` been a struct
that is not register-passable, such as `struct T(ImplicitlyCopyable)`,
whose copy copies its bits (`bitCopied`), $`x` would be copied and die
first, and `del 1` would be printed before `in 1` and after it. Generic code
copies a value whose type is a type parameter in the same way.

:::readable MojoGrimoire.Elab.bindsAfter MojoGrimoire.Elab.movedCopy? MojoGrimoire.Elab.silenced MojoGrimoire.Elab.fuseMove MojoGrimoire.Elab.moveCond MojoGrimoire.Elab.moveStmt MojoGrimoire.Elab.moveBlock
*Rule: moves into bindings and assignments.* A `var` binding or an
assignment whose value is a variable or a field that dies right after it moves
that value, also when the old value of the target dies first, when it can move
and the assignment's target shares no part with it. So in
`var k = h.t`, `h.t = h.u`, `h.u = k`, one after the other, nothing is copied.
A copy that nothing reads is not made. A variable that a `ref` or a kept view
needs in a literal, as in `var v = Span([x])`, moves into the literal too. Every statement of a block moves as these rules say,
each with the types of the variables declared before it. A declaration
leaves out the moves that are not made (`silenced`).
:::

:::readable MojoGrimoire.Elab.movedAside MojoGrimoire.Elab.movedAside.arg
*Rule: an assignment that takes its own target.* In `a = f(a)`, where $`f` owns its
parameter, $`a` moves out into a temporary first, and from there into the parameter. The value
of the call is then built in $`a`. So it is for the receiver in `a = a.m()`. When $`f` may
raise or returns a reference, $`a` moves right into the parameter.
:::

:::readable MojoGrimoire.Elab.stripStmt_movedCopy MojoGrimoire.Elab.stripBlock_silenced MojoGrimoire.Elab.stripBlock_fuseMove MojoGrimoire.Elab.stripExprs_apartArgs MojoGrimoire.Elab.stripExpr_movedAside MojoGrimoire.Elab.wayOf_moveCond MojoGrimoire.Elab.stripExpr_moveCond MojoGrimoire.Elab.stripStmt_moveStmt MojoGrimoire.Elab.stripBlock_moveBlock
*Theorem: moves add only drops.* Erasing the drops of a block with its
moves gives what erasing those of the block gives: a move is the value
of the variable, with the variable dying as it is read.
:::

:::readable MojoGrimoire.Elab.deathsAmong MojoGrimoire.Elab.deathsWithin MojoGrimoire.Elab.dyingOnce MojoGrimoire.Elab.dropsAround
*Definition: deaths written after the operands.* The variables that die at
the copies among the operands of an operation can be written as dying once
all operands are read, with those that die there already after them. Those that die at an element read late die once the
operation is done.
:::

:::readable MojoGrimoire.Elab.unmovePlace MojoGrimoire.Elab.unmoveExpr MojoGrimoire.Elab.unmoveExprs MojoGrimoire.Elab.unmoveStmt MojoGrimoire.Elab.unmoveBlock MojoGrimoire.Elab.unmoveFun MojoGrimoire.Elab.unmoveStruct MojoGrimoire.Elab.unmoveProgram
*Definition: moves written as transfers.* Every move of an explicit
program can be written as the transfer `p^` of its variable or field, a receiver that
moves into its method too; a temporary whose value moves into a method
is written as dying once the operands are read. The type
and ownership rules read an explicit program that way, so a variable
that moves is no longer initialized after its move, as after `x^`. A
variable that dies at a copy among some operands is written as dying after
them, and a copy that is not made, or a result that is not read, as one that
is made and dies at once; the result of a `return` dies in the cleanup that it goes to.
:::

:::readable MojoGrimoire.Elab.bareElement MojoGrimoire.Elab.lateDeaths MojoGrimoire.Elab.lateDeathsWithin MojoGrimoire.Elab.bareTarget MojoGrimoire.Elab.lateDeathsOf
*Definition: deaths at an element read late.* An element of an `Int` among the operands of an operation, as `n[z[i]]` in
`print(n[z[i]], bump(i))`, is read once the others are evaluated, and so is its index. A variable that dies there is written as dying
after the operation; so is one that dies in the index of an element of an element that an assignment writes back,
as in `n[s[i]][0] = 3`, since that index is got twice.
:::

```pins
MojoGrimoire.Elab.bindsAfter 10817238769308285120

MojoGrimoire.Elab.fuseMove 4514185162644704895

MojoGrimoire.Elab.moveStmt 5637507951175329318

MojoGrimoire.Elab.moveBlock 1281672554389084478

MojoGrimoire.Elab.stripBlock_fuseMove 5532099209918510877

MojoGrimoire.Elab.stripStmt_moveStmt 13712175722942406086

MojoGrimoire.Elab.stripBlock_moveBlock 12188430661705104210

MojoGrimoire.Elab.unmovePlace 5859435510218321384

MojoGrimoire.Elab.unmoveExpr 6803523604581959055

MojoGrimoire.Elab.unmoveExprs 111155060403242870

MojoGrimoire.Elab.unmoveStmt 4233351649426769937

MojoGrimoire.Elab.unmoveBlock 17267345751257818457

MojoGrimoire.Elab.unmoveFun 6619197160153503547

MojoGrimoire.Elab.unmoveStruct 17161035099156918548

MojoGrimoire.Elab.unmoveProgram 13844987140854143937

MojoGrimoire.Elab.movedCopy? 6647421179677732062

MojoGrimoire.Elab.stripStmt_movedCopy 17463857754111082226

MojoGrimoire.Elab.deathsAmong 16895858474054832959

MojoGrimoire.Elab.deathsWithin 14852848406790707248

MojoGrimoire.Elab.dyingOnce 41187931005881216

MojoGrimoire.Elab.dropsAround 8744329719076629979

MojoGrimoire.Elab.bareElement 7245276092620759539

MojoGrimoire.Elab.lateDeaths 17907904060914908872

MojoGrimoire.Elab.lateDeathsWithin 17349242427292254113

MojoGrimoire.Elab.bareTarget 15682347211251143035

MojoGrimoire.Elab.lateDeathsOf 14050398006410932807

MojoGrimoire.Elab.moveCond 3688212222176194690

MojoGrimoire.Elab.wayOf_moveCond 5043305043938451983

MojoGrimoire.Elab.stripExpr_moveCond 14025617317952186816

MojoGrimoire.Elab.silenced 2471722888769235220

MojoGrimoire.Elab.movedAside 2824578049682593988

MojoGrimoire.Elab.movedAside.arg 13502830926473349886

MojoGrimoire.Elab.stripBlock_silenced 3300850002242950306

MojoGrimoire.Elab.stripExprs_apartArgs 5724406798187874046

MojoGrimoire.Elab.stripExpr_movedAside 8302056668170502635
```
