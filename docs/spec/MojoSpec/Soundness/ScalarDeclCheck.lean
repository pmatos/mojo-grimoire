import VersoManual
import MojoGrimoire.Soundness.ScalarDeclCheck
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Checking scalar declarations" =>

:::moduleDocs (fingerprint := "5624051721033918972")
:::

:::readable MojoGrimoire.Soundness.ScalarStmtCheck.bind_ok MojoGrimoire.Soundness.ScalarStmtCheck.scalar_visible MojoGrimoire.Soundness.ScalarStmtCheck.scalar_declarable (fingerprint := "18382358122777589894")
A successful sequence of checker actions passes the state produced by the first action to the second. Both Int and Bool are visible types that can be declared.
:::

:::readable MojoGrimoire.Soundness.checkedScalarDecl (fingerprint := "18208718092884619723")
A declaration that passes flow checking has a fresh name. An initializer has its declared type. The declaration adds exactly one local to the front of the checker state, marked full when the declaration supplies a value.
:::

:::readable MojoGrimoire.Soundness.ScalarFrame.ownedScalars MojoGrimoire.Soundness.evalCheckedScalar (fingerprint := "9962700351358523761")
A frame of scalar cells supplies the ownership and type facts needed to check an expression. In such a frame with ordinary source names, a successful expression check preserves the checker state. The interpreter can evaluate the expression at its checked type at every fuel and stack depth, subject to resource exhaustion.
:::
