import MojoGrimoire.Soundness.CheckFunctions
import MojoGrimoire.Soundness.ScalarFrame
import MojoGrimoire.Soundness.StructArgs

/-!
Scalar and borrowed struct parameters give the starting frame of a
function. An initializer uses the same frame for its ordinary parameters
before adding the receiver.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

variable {prog : Program}

/-- The checker's state of a scalar parameter. -/
theorem paramState_scalar {prm : Param} (param : scalarParam prm = true) :
    (paramState prm).name = prm.name ∧ (paramState prm).ty = prm.ty ∧
      ScalarAccess (paramState prm).access ∧
      ((paramState prm).access == .owned) = (prm.conv == .owned) ∧
      (paramState prm).uninit = [] ∧ (paramState prm).held = [[]] := by
  rcases (scalarParam_parts param).1 with h | h | h <;> simp [paramState, h, ScalarAccess] <;> rfl

/-- A function starts with its parameters, listed in the reverse of their
order. -/
theorem funStart_names (prog : Program) (fd : FunDecl) (phase : Phase) :
    (funStart prog fd phase).vars.map VarState.name = (fd.params.map Param.name).reverse := by
  simp only [funStart]
  exact bodyStates_names fd

/-- The checker's state of a struct parameter. -/
theorem paramState_struct {prog : Program} {prm : Param} (param : structParam prog prm = true) :
    (paramState prm).name = prm.name ∧ (paramState prm).ty = prm.ty ∧
      (paramState prm).access = .readOnly ∧ ((paramState prm).access == .owned) = (prm.conv == .owned) := by
  have conv := (passedByValue_struct param).2
  have ro := Check.paramState_read conv
  refine ⟨Check.paramState_name prm, Check.paramState_ty prm, ro, ?_⟩
  rw [ro, conv]
  rfl

/-- The names of the variables that a call binds are its parameters'. -/
theorem ParamCells.names {params : List Param} {store : Array Value} {env : Env}
    (cells : ParamCells prog params store env) : env.map Prod.fst = params.map Param.name := by
  apply List.ext_getElem (by simp [cells.length])
  intro i h1 h2
  have lt : i < (params.zip env).length := by simp [List.length_zip, cells.length] at h1 ⊢; omega
  have mem := List.getElem_mem (l := params.zip env) lt
  simp only [List.getElem_zip] at mem
  simpa using (cells.cells _ _ mem).1

/-- The variables that a call binds to scalar and struct parameters of
distinct names agree with the checker's start of the function. -/
theorem ParamCells.frame {fd : FunDecl} {store : Array Value} {env : Env} (phase : Phase)
    (cells : ParamCells prog fd.params store env)
    (params : ∀ prm ∈ fd.params, scalarParam prm = true ∨ structParam prog prm = true)
    (distinct : (fd.params.map Param.name).Nodup) (noDeinit : NoDeinit prog) :
    ScalarFrame prog store (funStart prog fd phase).vars env := by
  have notOut : ∀ prm ∈ fd.params, prm.conv ≠ .out := by
    intro prm mem h
    rcases params prm mem with param | param
    · have hc := (Bool.and_eq_true_iff.mp param).1
      rw [h] at hc
      simp at hc
    · have hc := (Bool.and_eq_true_iff.mp param).1
      rw [h] at hc
      simp at hc
  have bs := bodyStates_of_no_out fd notOut
  have names : ((fd.params.reverse.map paramState).map VarState.name) = (fd.params.map Param.name).reverse := by
    simpa [funStart, bs] using funStart_names prog fd phase
  simp only [funStart, bs]
  have envNames := cells.names
  have envDistinct : (env.map Prod.fst).Nodup := envNames ▸ distinct
  have perm : ((fd.params.reverse.map paramState).map VarState.name).Perm (env.map Prod.fst) := by
    rw [names, envNames]
    exact List.reverse_perm _
  have nodup : ((fd.params.reverse.map paramState).map VarState.name).Nodup := by
    rw [names]
    exact (List.reverse_perm _).nodup_iff.mpr distinct
  have access : ∀ prm ∈ fd.params, ScalarAccess (paramState prm).access := fun prm mem =>
    (params prm mem).elim (fun p => (paramState_scalar p).2.2.1) (fun p => .inr (.inl (paramState_struct p).2.2.1))
  have plain : ∀ v ∈ fd.params.reverse.map paramState, ¬ v.access matches .alias .. := fun v mem => by
    obtain ⟨prm, hp, rfl⟩ := List.mem_map.mp mem
    rcases access prm (List.mem_reverse.mp hp) with h | h | h <;> rw [h] <;> simp
  have entry : ∀ prm ∈ fd.params, ∀ a, env.lookup (paramState prm).name = some a →
      ∃ c, (prm, c) ∈ fd.params.zip env ∧ c.1 = prm.name ∧ c.2 = a := fun prm hp a la => by
    obtain ⟨c, hc⟩ := exists_zip_of_mem_left cells.length.symm hp
    obtain ⟨name, -⟩ := cells.cells prm c hc
    rw [Check.paramState_name, ← name, lookup_of_mem envDistinct (List.of_mem_zip hc).2] at la
    exact ⟨c, hc, name, Option.some.inj la⟩
  refine ⟨perm, nodup, fun v mem _ => ?_, fun v mem free => ?_, ?_, RefFrame.start plain env,
    PositionalRooted.start plain, fun b mem => ?_, noDeinit⟩
  · obtain ⟨prm, hp, rfl⟩ := List.mem_map.mp mem
    have hp := List.mem_reverse.mp hp
    obtain ⟨b, hb⟩ := exists_zip_of_mem_left cells.length.symm hp
    obtain ⟨name, r, w, binding, part, typed, root⟩ := cells.cells prm b hb
    have found := lookup_of_mem envDistinct (List.of_mem_zip hb).2
    rcases params prm hp with param | param
    · obtain ⟨vname, vty, access, owned, uninit, held⟩ := paramState_scalar param
      have scalar := (scalarParam_parts param).2
      have typed := typed.toScalar scalar
      have atRoot : r.path = [] := root.resolve_right fun ⟨⟨S, hS⟩, _⟩ => by
        rcases scalar with h | h <;> rw [hS] at h <;> cases h
      refine ⟨r, w, ?_, part, .inl ⟨atRoot, access, .inl (vty ▸ scalar),
        .inr (.scalar (vty ▸ typed)), fun _ => .scalar (vty ▸ typed), fun h => by simp [held, initialized] at h,
        fun _ => vty ▸ typed⟩⟩
      rw [vname, ← name, found, binding]
      simp [partBinding, vty, owned]
    · obtain ⟨vname, vty, readOnly, owned⟩ := paramState_struct param
      obtain ⟨S, hS⟩ := structParam_ty param
      have sroot : StructRoot store r := root.elim (fun atRoot => .ofRoot atRoot part (hS ▸ typed)) (·.2)
      refine ⟨r, w, ?_, part, .inr ⟨⟨readOnly, vty ▸ ⟨S, hS⟩, vty ▸ typed⟩, sroot⟩⟩
      rw [vname, ← name, found, binding]
      simp [partBinding, vty, owned]
  · obtain ⟨prm, hp, rfl⟩ := List.mem_map.mp mem
    exact absurd (access prm (List.mem_reverse.mp hp)) free
  · intro v hv w hw ne a b la lb _ _ over
    obtain ⟨prm, hp, rfl⟩ := List.mem_map.mp hv
    obtain ⟨prm', hp', rfl⟩ := List.mem_map.mp hw
    obtain ⟨c, hc, name, rfl⟩ := entry prm (List.mem_reverse.mp hp) a la
    obtain ⟨c', hc', name', rfl⟩ := entry prm' (List.mem_reverse.mp hp') b lb
    have names : c.1 ≠ c'.1 := by rw [name, name']; simpa [Check.paramState_name] using ne
    obtain ⟨r, r'⟩ := cells.apart prm c hc prm' c' hc' names over
    exact ⟨Check.paramState_read r, Check.paramState_read r'⟩
  · obtain ⟨q, hq⟩ := exists_zip_of_mem cells.length mem
    obtain ⟨-, r, w, binding, part, -⟩ := cells.cells q b hq
    rw [binding]
    exact partAt_lt part

end MojoGrimoire.Soundness
