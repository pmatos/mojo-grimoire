import MojoGrimoireProofs.Check.ElaborationDyingEntry
import MojoGrimoireProofs.Check.EnvCases

/-!
Changing the declaration environment and making parameter lifetimes explicit
preserve the actual checked result for an empty ordinary function or method.
A successful result without a missing return supplies the convention and
reference-origin facts required to transport it across the two programs.
-/

namespace MojoGrimoire.Check.FunctionExitPreservation

open MojoGrimoire.Core MojoGrimoire.Elab

theorem good_origin (p : Program) (fd : FunDecl) (mode : Bool) (ph : Phase) (stage : Stage) (owner : Option (Option Name))
    (empty : fd.body = []) (available : isUnavailable p fd.name = false) (events : List InstEvent) (valid : checkBody p mode ph stage fd owner = .ok (none,events)) : fd.origin = none := by
  let byValue := Thunk.mk fun _ : Unit => owner.any (fun s => resolvesBefore p (s,fd.name))
  cases sig : checkSignature p fd <;> simp only [checkBody,sig,Bind.bind,Except.bind] at valid
  next err => cases valid
  next _ =>
    cases origin : checkOrigin p fd byValue (owner.join.elim fd.name (· ++ "." ++ fd.name)) with
    | error err => simp only [byValue] at origin; rw [origin] at valid; cases valid
    | ok token =>
      have same := origin
      simp only [byValue] at same
      rw [same] at valid
      cases h : fd.origin with
      | none => rfl
      | some os =>
        simp [empty,checkBlock,h,exitOutside_nil,available] at valid
        simp [StateT.bind, StateT.run, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure,
          Except.pure, bind, Except.bind] at valid
        split at valid
        · split at valid
          · cases valid
          · split at valid <;> cases valid
        · cases valid

end MojoGrimoire.Check.FunctionExitPreservation
