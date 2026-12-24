import MojoGrimoireProofs.Check.ElaborationDecl

/-!
The two programs visit corresponding bodies even when declaration metadata
requires the default order. Free functions, initializers, methods and
destructors each carry their actual validation action and location. The
condition required of a pair of bodies is supplied by the phase using it.
-/

namespace MojoGrimoire.Check.ValidationPreservation

open MojoGrimoire.Core MojoGrimoire.Elab DeclPreservation

theorem member_sim (p : Program) (strict : Bool) {R : BodyCheck → BodyCheck → Prop} (sim : Bodies p strict R) (i : Nat) (sd : StructDecl)
    (hs : p.structs[i]? = some sd) (m : Member) :
  MemberSim R (memberCheck p strict sd (resolvedInOrder p) m)
    (memberCheck (elabProgram p) strict (elabStruct p sd) (resolvedInOrder (elabProgram p)) m) := by
  cases m with
  | field j => trivial
  | init => cases h : sd.init with
    | none => simp [memberCheck,elabStruct,h,MemberSim]
    | some fd => exact (by simpa only [memberCheck,elabStruct,h,Option.map_some,MemberSim,true_and] using sim.inits i sd hs fd h)
  | method j => cases h : sd.methods[j]? with
    | none => simp [memberCheck,elabStruct,h,MemberSim]
    | some fd => simpa [memberCheck,elabStruct,elabFun,h,MemberSim] using sim.methods i sd hs j fd h
  | deinit => cases h : sd.deinit with
    | none => simp [memberCheck,elabStruct,h,MemberSim]
    | some b => simpa [memberCheck,elabStruct,h,MemberSim] using sim.deinits i sd hs b h


end MojoGrimoire.Check.ValidationPreservation
