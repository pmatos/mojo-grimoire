import VersoManual
import MojoGrimoire.Soundness.ScalarScope
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Execution of scalar blocks" =>

:::moduleDocs (fingerprint := "1971516500692302511")
:::

A nested block may add local bindings and write to the cells of its enclosing scope.

:::readable MojoGrimoire.Soundness.ScopePost MojoGrimoire.Soundness.ScopePost.same MojoGrimoire.Soundness.ScopePost.decl (fingerprint := "5671314448714972544")
The locals introduced by a block form a prefix of its final environment. Their number equals the number of declarations added to its validation state. A statement that declares no variable adds no binding. An individual declaration adds one.
:::

:::readable MojoGrimoire.Soundness.ScopePost.then_ MojoGrimoire.Soundness.ScopePost.exit (fingerprint := "2465613775803409040")
Running two pieces of a block concatenates their new bindings in reverse declaration order. Leaving a nested block discards precisely that prefix, keeping updates to outer cells.
:::

:::readable MojoGrimoire.Soundness.RunsBlock MojoGrimoire.Soundness.RunsStmt MojoGrimoire.Soundness.RunsBlock.cons MojoGrimoire.Soundness.RunsBlock.nil MojoGrimoire.Soundness.RunsStmt.pass (fingerprint := "17269911890139756301")
Execution of a statement or block preserves the corresponding store agreement and records its new bindings. The empty block and pass statement preserve the frame, and sequential execution passes the resulting frame to the suffix.
:::

:::readable MojoGrimoire.Soundness.RunsStmt.declare MojoGrimoire.Soundness.RunsStmt.assign MojoGrimoire.Soundness.RunsStmt.print (fingerprint := "1186471530055545805")
A scalar declaration enters one fresh name. Assignment updates an existing cell. Printing values leaves all local bindings intact.
:::
