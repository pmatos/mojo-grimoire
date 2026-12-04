import VersoManual
import MojoGrimoire.Soundness.ScalarScope
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Execution of scalar blocks" =>

:::moduleDocs (fingerprint := "10661329230833899974")
:::

A nested block may add local bindings and write to the cells of its enclosing scope.

:::readable MojoGrimoire.Soundness.ScopePost MojoGrimoire.Soundness.ScopePost.same MojoGrimoire.Soundness.ScopePost.decl (fingerprint := "3173095259602241983")
The locals introduced by a block form a prefix of its final environment. Their number equals the number of declarations added to its validation state. The block changes no cell of the store it started from that the starting variables do not name, and its new locals live in new cells. A statement that declares no variable adds no binding. An individual declaration adds one.
:::

:::readable MojoGrimoire.Soundness.ScopePost.then_ MojoGrimoire.Soundness.ScopePost.exit (fingerprint := "4305277122766122930")
Running two pieces of a block concatenates their new bindings in reverse declaration order. Together they change no cell that the starting variables do not name, since the first adds its locals in new cells. Leaving a nested block discards precisely that prefix, keeping updates to outer cells.
:::

:::readable MojoGrimoire.Soundness.RunsBlock MojoGrimoire.Soundness.RunsStmt MojoGrimoire.Soundness.RunsBlock.cons MojoGrimoire.Soundness.RunsBlock.nil MojoGrimoire.Soundness.RunsStmt.pass (fingerprint := "10708023454106115085")
When every function is safe to call with less fuel, execution of a statement or block preserves the corresponding store agreement and records its new bindings. The empty block and pass statement preserve the frame, and sequential execution passes the resulting frame to the suffix.
:::

:::readable MojoGrimoire.Soundness.RunsStmt.declare MojoGrimoire.Soundness.RunsStmt.assign MojoGrimoire.Soundness.RunsStmt.print (fingerprint := "1186471530055545805")
A scalar declaration enters one fresh name. Assignment updates an existing cell. Printing values leaves all local bindings intact.
:::
