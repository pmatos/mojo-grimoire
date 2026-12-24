import MojoGrimoireProofs.Check.ElaborationFlow

/-!
The recheck of an elaborated program visits the bodies of its free functions
and of its struct members. Each has a source counterpart, including the
destructor, whose receiver fields end independently.
-/

namespace MojoGrimoire.Check.ValidationPreservation
open MojoGrimoire.Core MojoGrimoire.Elab DeclPreservation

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

end MojoGrimoire.Check.ValidationPreservation
