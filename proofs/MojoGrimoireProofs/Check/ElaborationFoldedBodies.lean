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

theorem namedMember_witness (p : Program) (i : Nat) (sd : StructDecl) (has : p.structs[i]? = some sd) (m : Member) (a : NamedFun)
    (found : namedMember (elabStruct p sd) m = some a) : ∃ fd, namedMember sd m = some (a.1,fd) ∧ LoweredBody p fd a.2 := by
  cases m with
  | field j => cases found
  | init => cases h : sd.init with
    | none => simp [namedMember,elabStruct,h] at found
    | some fd => simp only [namedMember,elabStruct,h,Option.map_some,Option.some.injEq] at found; subst a
                 exact ⟨fd,by simp [namedMember,h],.init _ _ has _ h⟩
  | method j => cases h : sd.methods[j]? with
    | none => simp [namedMember,elabStruct,h] at found
    | some fd => simp only [namedMember,elabStruct,List.getElem?_map,h,Option.map_some,Option.some.injEq] at found; subst a
                 exact ⟨fd,by simp [namedMember,h,elabFun],.method _ _ has _ _ h⟩
  | deinit => cases h : sd.deinit with
    | none => simp [namedMember,elabStruct,h] at found
    | some b => simp only [namedMember,elabStruct,h,Option.map_some,Option.some.injEq] at found; subst a
                exact ⟨_,by simp [namedMember,h],.deinit _ _ has _ h⟩

theorem sourceBodies_witness (p : Program) (a : NamedFun) (member : a ∈ sourceBodies (elabProgram p)) :
    ∃ fd, (a.1,fd) ∈ sourceBodies p ∧ LoweredBody p fd a.2 := by
  have fs : (elabProgram p).funs = p.funs.map (elabFun p) := rfl
  have ss : (elabProgram p).structs = p.structs.map (elabStruct p) := rfl
  simp only [sourceBodies,declOrder_eq,List.mem_append,List.mem_flatMap] at member ⊢
  rcases member with ⟨d,mem,select⟩ | ⟨d,mem,select⟩
  · cases d with
    | struct i ms => cases select
    | func i => cases h : p.funs[i]? with
      | none => simp [fs,h] at select
      | some fd =>
        simp only [fs,List.getElem?_map,h,Option.map_some,Option.toList_some,List.mem_singleton] at select
        subst a
        exact ⟨fd,.inl ⟨.func i,mem,by simp [h,elabFun]⟩,.function i fd h⟩
  · cases d with
    | func i => cases select
    | struct i ms => cases h : p.structs[i]? with
      | none => simp [ss,h] at select
      | some sd =>
        simp only [ss,List.getElem?_map,h,Option.map_some,List.mem_filterMap] at select
        obtain ⟨m,hm,act⟩ := select
        obtain ⟨fd,base,pair⟩ := namedMember_witness p i sd h m a act
        refine ⟨fd,.inr ⟨.struct i ms,mem,?_⟩,pair⟩
        simp only [h,List.mem_filterMap]
        exact ⟨m,hm,base⟩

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

/-- It suffices to preserve successful folded validation of each individual
body. The declaration schedule and lookup are discharged here. -/
theorem folded_of_bodies (p : Program) (sim : ∀ a b, LoweredBody p a b →
    Accepts (checkBody p false .type .ends a true) → Accepts (checkBody (elabProgram p) false .type .ends b true))
    (ok : checkFolded p = .ok ()) : checkFolded (elabProgram p) = .ok () := by
  apply (folded_iff _).mpr
  intro a mem
  obtain ⟨fd,found,pair⟩ := sourceBodies_witness p a mem
  exact sim fd a.2 pair ((folded_iff _).mp ok (a.1,fd) found)
end MojoGrimoire.Check.ValidationPreservation
