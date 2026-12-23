import MojoGrimoireProofs.Check.ElaborationDecl

/-!
The two programs visit corresponding bodies even when declaration metadata
requires the default order. Free functions, initializers, methods and
destructors each carry their actual validation action and location. The
condition required of a pair of bodies is supplied by the phase using it.
-/

namespace MojoGrimoire.Check.ValidationPreservation

open MojoGrimoire.Core MojoGrimoire.Elab DeclPreservation

abbrev BodyCheck := Phase → Stage → Except CheckError BodyResult
abbrev MemberAction := Name × BodyCheck

/-- The selected validation actions correspond at every declaration of the
original program. Out-of-range positions require no additional hypothesis. -/
structure Bodies (p : Program) (strict : Bool) (R : BodyCheck → BodyCheck → Prop) : Prop where
  funs : ∀ (i : Nat) fd, p.funs[i]? = some fd →
    R (fun ph st => checkFun p strict ph st fd) (fun ph st => checkFun (elabProgram p) strict ph st (elabFun p fd))
  inits : ∀ (i : Nat) sd, p.structs[i]? = some sd → ∀ fd, sd.init = some fd →
    R (fun ph st => checkInit p strict ph st sd.name fd) (fun ph st => checkInit (elabProgram p) strict ph st sd.name (elabFun p fd))
  methods : ∀ (i : Nat) sd, p.structs[i]? = some sd → ∀ (j : Nat) fd, sd.methods[j]? = some fd →
    R (fun ph st => checkMethod p strict ph st sd.name fd) (fun ph st => checkMethod (elabProgram p) strict ph st sd.name (elabFun p fd))
  deinits : ∀ (i : Nat) sd, p.structs[i]? = some sd → ∀ b, sd.deinit = some b →
    R (fun ph st => checkBody p strict ph st (deinitDecl sd.name b))
      (fun ph st => checkBody (elabProgram p) strict ph st (deinitDecl sd.name (elabDeinit p sd b)))

/-- Selected members have the same location and their validated bodies
satisfy the specified relation. An absent member stays absent. -/
def MemberSim (R : BodyCheck → BodyCheck → Prop) (old new : Option MemberAction) : Prop := match old,new with
  | none,none => True
  | some (w,c), some (v,d) => w = v ∧ R c d
  | _,_ => False


end MojoGrimoire.Check.ValidationPreservation
