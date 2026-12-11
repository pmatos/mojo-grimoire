import VersoManual
import MojoGrimoire.Soundness.ScalarScope
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Execution of scalar blocks" =>

:::moduleDocs
:::

A nested block may add local bindings and write to the cells of its enclosing scope.

:::readable MojoGrimoire.Soundness.ScopePost MojoGrimoire.Soundness.ScopePost.same MojoGrimoire.Soundness.ScopePost.decl
The locals introduced by a block form a prefix of its final environment. Their number equals the number of declarations added to its validation state, and the variables after them have the names of the variables the block started with. The block changes no cell of the store it started from that the starting variables do not name, and its new locals live in new cells or, references bound with `ref`, in cells of the starting variables. A statement that declares no variable, and keeps the names of the variables, adds no binding. An individual declaration adds one.
:::

:::readable MojoGrimoire.Soundness.ScopePost.then_ MojoGrimoire.Soundness.ScopePost.exit
Running two pieces of a block concatenates their new bindings in reverse declaration order. Together they change no cell that the starting variables do not name, since the first adds its locals in new cells or in cells of the starting variables. Leaving a nested block that started from a frame of the outer variables discards precisely that prefix, keeping updates to outer cells.
:::

:::readable MojoGrimoire.Soundness.ReturnPost MojoGrimoire.Soundness.RunsBlock MojoGrimoire.Soundness.RunsStmt MojoGrimoire.Soundness.ReturnPost.after MojoGrimoire.Soundness.RunsBlock.cons MojoGrimoire.Soundness.RunsBlock.nil MojoGrimoire.Soundness.RunsStmt.ofExec MojoGrimoire.Soundness.RunsStmt.pass
When every function is safe to call with less fuel, execution of a statement or block preserves the corresponding store agreement and records its new bindings. It finishes normally only where it is marked as able to. A `return` inside it gives back a value of the result type of the body, changes no cell that the starting variables do not name, whatever ran before it, and leaves a whole value of its type in the cell of each starting variable that the function does not own and that is no reference bound with `ref`. The empty block and pass statement preserve the frame, and sequential execution passes the resulting frame to the suffix, which runs only if the statement before it can finish.
:::

:::readable MojoGrimoire.Soundness.RunsStmt.declare MojoGrimoire.Soundness.RunsStmt.assign MojoGrimoire.Soundness.RunsStmt.print
A declaration of a scalar, or of a list of scalars, under a name other than `_`, enters one fresh name, when its initializer, if any, runs and gives a value of the declared type. Assignment to a variable, an owned one or a `mut` parameter, so one that shares its cell with no other variable that is no reference, updates its existing cell, and keeps the variable's name, type and access. Printing scalar values and literal text leaves all local bindings intact.
:::

```pins
MojoGrimoire.Soundness.ScopePost 14832049370574044229

MojoGrimoire.Soundness.ScopePost.same 9670205621059942358

MojoGrimoire.Soundness.ScopePost.decl 16727256741110065432

MojoGrimoire.Soundness.ScopePost.then_ 16377317909467389982

MojoGrimoire.Soundness.ScopePost.exit 16450822998838295539

MojoGrimoire.Soundness.ReturnPost 3332489269271565409

MojoGrimoire.Soundness.RunsBlock 8638277369406288992

MojoGrimoire.Soundness.RunsStmt 17260122280129512122

MojoGrimoire.Soundness.ReturnPost.after 14390302666777290990

MojoGrimoire.Soundness.RunsBlock.cons 1084394149445989929

MojoGrimoire.Soundness.RunsBlock.nil 4573132301427284853

MojoGrimoire.Soundness.RunsStmt.ofExec 4132444986619629993

MojoGrimoire.Soundness.RunsStmt.pass 5248710741833394884

MojoGrimoire.Soundness.RunsStmt.declare 9999881301002910608

MojoGrimoire.Soundness.RunsStmt.assign 12248925441020348568

MojoGrimoire.Soundness.RunsStmt.print 12612512526065084870
```
