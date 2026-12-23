import MojoGrimoireProofs.Check.ElementRead
import MojoGrimoire.Check.Stmt
import MojoGrimoireProofs.Check.ListElementWrite

/-! A method on a named list uses a
variable receiver and scalar arguments. Neither its returned value nor
its receiver contributes a reference origin. -/

namespace MojoGrimoire.Check
open MojoGrimoire.Core TypeCleanup


/-- A list method of known result signature returns no reference when
that signature has no origin. -/
theorem tempOrigin_listMethod {prog : Program} {s : State} {x name : Name} {v : VarState} {u : Ty}
    {args : List Expr} {sig : Signature} (found : s.vars.find? (·.name == x) = some v)
    (list : v.ty = .list u) (known : methodSig prog (.list u) name args.length = .ok sig) (origin : sig.origin = none) :
    (tempOrigin prog false (.method (.var x) name args)).run s = .ok (false, s) := by
  obtain ⟨self, params, t, os, generic⟩ := sig
  dsimp only at origin
  subst os
  have ty : (placeTy prog (.var x)).run s = .ok (.list u, s) := list ▸ placeTy_found found
  rw [tempOrigin]
  have noRef : (tryCatch (do pure (methodSig prog (← placeTy prog (.var x)) name args.length).toOption)
      fun _ => pure none).run s = .ok (some ⟨self, params, t, none, generic⟩, s) := by
    change Except.tryCatch ((do pure (methodSig prog (← placeTy prog (.var x)) name args.length).toOption : CheckM _).run s) _ = _
    rw [bind_value ty, known]
    rfl
  rw [bind_value noRef]
  rfl


/-- A list method is checked the same way when its value is assigned to
a local. The assignment's destination affects other expression forms. -/
theorem checkExprAs_methodRootModes (prog : Program) (recv name x : Name) (args : List Expr) :
    checkExprAs prog false (.method (.var recv) name args) false (some (.var x)) =
      checkExpr prog (.method (.var recv) name args) := by
  unfold checkExpr
  rw [checkExprAs, checkExprAs]

end MojoGrimoire.Check
