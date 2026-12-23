import MojoGrimoireProofs.Check.ElaborationTypeRead
import MojoGrimoireProofs.Check.ElaborationDropRead
import MojoGrimoireProofs.Check.ElementRead
import MojoGrimoireProofs.Check.ArgOrderFacts

/-!
Checks that preserve reachability and every variable record. A check may
record changes, invalidate references, switch its phase for a while or
record instantiation events. A check that can only fail, such as the diagnostic a misfit
reports after typing its operands, leaves them too. Probes that read the
state to decide a type, a location or an order leave the whole state.
The expression and statement facts of `MojoGrimoire.Check.KeepExpr` and
`MojoGrimoire.Check.KeepStmt` are built from these.
The drops proof of #34 step 5 (`34-5d-drops`) and #35 step 3 are to
build on this module once they extend the statement induction of
`MojoGrimoire.Check.KeepBlock` to the statements they admit that are not
plain yet, such as moves, method calls and field writes.
-/

namespace MojoGrimoire.Check.Untouched

open MojoGrimoire.Core ElaborationFrame CallInput TypeCleanup

theorem Preserves.copyLast {α view : Type} {observe : State → view} {act : CheckM α}
    (check : Preserves observe act) : Preserves observe (copyLast act) :=
  fun s out a ok => check s out a (copy_last_ok act s out a ok)

theorem Preserves.callOrder {α view : Type} {observe : State → view} (typing : CheckM Unit)
    (arity : Option CheckError) (locs : List PassedLoc) {act : CheckM α}
    (check : Preserves observe act) : Preserves observe (callOrder typing arity locs act) :=
  fun s out a ok => check s out a (order_ok typing arity locs act s out a ok)

theorem Preserves.deferList? {α view : Type} {observe : State → view} (retry : Bool)
    (rest : Option (CheckError → CheckM Unit)) (typing : CheckM Unit) {act : CheckM α}
    (check : Preserves observe act) : Preserves observe (deferList? retry rest typing act) :=
  Preserves.agrees check (deferList?_agrees retry rest typing act)

end MojoGrimoire.Check.Untouched
