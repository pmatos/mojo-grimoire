import MojoGrimoireProofs.Check.ElaborationFlow

/-!
A folded condition requests validation across the ordered free functions and
actual struct members. Each such declaration has a source counterpart,
including the destructor whose receiver fields end independently.
-/

namespace MojoGrimoire.Check.ValidationPreservation
open MojoGrimoire.Core MojoGrimoire.Elab DeclPreservation

/-- One actual declaration in the two programs, with the correct lowering for
an ordinary function body or a fieldwise destructor body. -/
inductive LoweredBody (p : Program) : FunDecl → FunDecl → Prop where
  | function (i : Nat) (fd : FunDecl) (has : p.funs[i]? = some fd) : LoweredBody p fd (elabFun p fd)
  | init (i : Nat) (sd : StructDecl) (has : p.structs[i]? = some sd) (fd : FunDecl) (mem : sd.init = some fd) :
      LoweredBody p fd (elabFun p fd)
  | method (i : Nat) (sd : StructDecl) (has : p.structs[i]? = some sd) (j : Nat) (fd : FunDecl) (mem : sd.methods[j]? = some fd) :
      LoweredBody p fd (elabFun p fd)
  | deinit (i : Nat) (sd : StructDecl) (has : p.structs[i]? = some sd) (body : List Stmt) (mem : sd.deinit = some body) :
      LoweredBody p (deinitDecl sd.name body) (deinitDecl sd.name (elabDeinit p sd body))

abbrev NamedFun := Name × FunDecl

def namedMember (sd : StructDecl) : Member → Option NamedFun
  | .init => sd.init.map (sd.name ++ ".__init__", ·)
  | .deinit => sd.deinit.map fun body => (sd.name ++ ".__deinit__",deinitDecl sd.name body)
  | .method j => sd.methods[j]?.map fun fd => (sd.name ++ "." ++ fd.name,fd)
  | .field _ => none

def foldStep (p : Program) : NamedFun → Except Rejection (ForInStep PUnit)
  | (w,fd) => do
    let _ ← (checkBody p false .type .ends fd true).mapError (⟨w, ·⟩)
    return .yield .unit

/-- Exact acceptance criterion for the folded-condition phase. -/
theorem folded_iff (p : Program) : checkFolded p = .ok () ↔
    ∀ a ∈ sourceBodies p, Accepts (checkBody p false .type .ends a.2 true) := by
  have success (a : NamedFun) (b : ForInStep PUnit) : foldStep p a = .ok b ↔
      Accepts (checkBody p false .type .ends a.2 true) ∧ b = .yield .unit := by
    obtain ⟨w,fd⟩ := a
    cases h : checkBody p false .type .ends fd true <;> simp [foldStep,h,Except.mapError,Accepts,Bind.bind,Except.bind,Pure.pure,Except.pure,eq_comm]
  change (do let _ ← forIn (sourceBodies p) PUnit.unit fun a _ => foldStep p a; pure ()) = .ok () ↔ _
  rw [seq_success,list_steps]
  · simp [success,Except.pure,Pure.pure]
  · exact fun a _ b h => ((success a b).mp h).2
end MojoGrimoire.Check.ValidationPreservation
