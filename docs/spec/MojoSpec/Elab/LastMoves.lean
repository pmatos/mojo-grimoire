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
a field of a `@fieldwise_init` initializer, is copied, and when that copy
is its last use it dies right after it. Mojo moves it instead: the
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
first, and `del 1` would be printed before `in 1` and after it.

:::readable MojoGrimoire.Elab.placeMentions MojoGrimoire.Elab.exprMentions MojoGrimoire.Elab.exprsMentions MojoGrimoire.Elab.movable
*Definition: a variable that can move.* A variable is named in an
operation once for each place of the operation that starts from it. A
variable can move at its last use unless it is a hidden variable, its
copy is a bit copy of a struct that is not register-passable, or its
type needs no destruction, where a copy and a move cannot be told
apart.
:::

:::readable MojoGrimoire.Elab.movesTo MojoGrimoire.Elab.moveArg MojoGrimoire.Elab.movedArg MojoGrimoire.Elab.moveArgs MojoGrimoire.Elab.movedArgs MojoGrimoire.Elab.moveOp
*Rule: moves into arguments.* An argument of a call, a method call, a
call of a function value or a list literal that is a variable itself,
not a field, an element or a reference, moves when the parameter that
takes it owns it, a `var` or a `deinit` parameter or an element of the
literal, the variable dies as the operation reads its operands, the
operation names it only once, and it can move. It then no longer dies
there: the parameter has its value.
:::

:::readable MojoGrimoire.Elab.moveExpr MojoGrimoire.Elab.moveExprs
*Rule: moves in an expression.* Every operation of an expression moves
its arguments as the rule above says, the inner operations first. The
calls that locate a reference are left as they are.
:::

:::readable MojoGrimoire.Elab.bindsAfter MojoGrimoire.Elab.fuseMove MojoGrimoire.Elab.moveStmt MojoGrimoire.Elab.moveBlock
*Rule: moves into bindings and assignments.* A `var` binding or an
assignment whose value is a variable that dies right after it moves the
variable, when the variable can move and the assignment's target does
not start from it. Every statement of a block moves as these rules say,
each with the types of the variables declared before it.
:::

:::readable MojoGrimoire.Elab.stripExpr_moveArg MojoGrimoire.Elab.stripExprs_moveArgs MojoGrimoire.Elab.stripExpr_moveOp MojoGrimoire.Elab.stripExpr_moveExpr MojoGrimoire.Elab.stripExprs_moveExprs MojoGrimoire.Elab.stripBlock_fuseMove MojoGrimoire.Elab.stripStmt_moveStmt MojoGrimoire.Elab.stripBlock_moveBlock
*Theorem: moves add only drops.* Erasing the drops of a block with its
moves gives what erasing those of the block gives: a move is the value
of the variable, with the variable dying as it is read.
:::

:::readable MojoGrimoire.Elab.unmovePlace MojoGrimoire.Elab.unmoveExpr MojoGrimoire.Elab.unmoveExprs MojoGrimoire.Elab.unmoveStmt MojoGrimoire.Elab.unmoveBlock MojoGrimoire.Elab.unmoveFun MojoGrimoire.Elab.unmoveStruct MojoGrimoire.Elab.unmoveProgram
*Definition: moves written as transfers.* Every move of an explicit
program can be written as the transfer `x^` of its variable. The type
and ownership rules read an explicit program that way, so a variable
that moves is no longer initialized after its move, as after `x^`.
:::

```pins
MojoGrimoire.Elab.placeMentions 10482955410398719997

MojoGrimoire.Elab.exprMentions 1619849465221954898

MojoGrimoire.Elab.exprsMentions 3677222927882340915

MojoGrimoire.Elab.movable 2852958196972210936

MojoGrimoire.Elab.movesTo 1891251741939818169

MojoGrimoire.Elab.moveArg 8055815875877539265

MojoGrimoire.Elab.movedArg 11082850237488513228

MojoGrimoire.Elab.moveArgs 7775605282585312938

MojoGrimoire.Elab.movedArgs 2351011272724599671

MojoGrimoire.Elab.moveOp 10345792279165244118

MojoGrimoire.Elab.moveExpr 15960009102593131055

MojoGrimoire.Elab.moveExprs 11757319988722824219

MojoGrimoire.Elab.bindsAfter 16883820515821233880

MojoGrimoire.Elab.fuseMove 14945083754779950640

MojoGrimoire.Elab.moveStmt 926566354164746188

MojoGrimoire.Elab.moveBlock 18399724728340205910

MojoGrimoire.Elab.stripExpr_moveArg 10880899320504197802

MojoGrimoire.Elab.stripExprs_moveArgs 3716458904127911245

MojoGrimoire.Elab.stripExpr_moveOp 13420295905592914303

MojoGrimoire.Elab.stripExpr_moveExpr 6829063915364837886

MojoGrimoire.Elab.stripExprs_moveExprs 17158287676302487833

MojoGrimoire.Elab.stripBlock_fuseMove 5532099209918510877

MojoGrimoire.Elab.stripStmt_moveStmt 13712175722942406086

MojoGrimoire.Elab.stripBlock_moveBlock 12188430661705104210

MojoGrimoire.Elab.unmovePlace 2980636721750424268

MojoGrimoire.Elab.unmoveExpr 8783470075073115896

MojoGrimoire.Elab.unmoveExprs 9603219043185819877

MojoGrimoire.Elab.unmoveStmt 1511278984134494341

MojoGrimoire.Elab.unmoveBlock 17939161731285896219

MojoGrimoire.Elab.unmoveFun 18210064332260779432

MojoGrimoire.Elab.unmoveStruct 8419979670099336285

MojoGrimoire.Elab.unmoveProgram 5956527974392429606
```
