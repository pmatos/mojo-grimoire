import MojoGrimoireProofs.Soundness.CheckFunctions
import MojoGrimoireProofs.Soundness.ScalarFrame
import MojoGrimoireProofs.Soundness.StructArgs

/-!
Scalar, list and borrowed struct parameters give the starting frame of a
function. An initializer uses the same frame for its ordinary parameters
before adding the receiver.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

variable {prog : Program}

/-- All three ordinary parameter conventions start with a value, which is no
view of another. -/
theorem paramState_ordinary {prm : Param} (plain : ∀ u k, prm.ty ≠ .listIter u (.view k))
    (conv : prm.conv = .read ∨ prm.conv = .owned ∨ prm.conv = .mutable) :
    (paramState prm).name = prm.name ∧ (paramState prm).ty = prm.ty ∧
      ScalarAccess (paramState prm).access ∧
      ((paramState prm).access == .owned) = (prm.conv == .owned) ∧
      (paramState prm).uninit = [] ∧ (paramState prm).held = [[]] := by
  have held (a : Access) : paramState.held prm a = a := by
    unfold paramState.held
    split
    · next u k eq => exact absurd eq (plain u k)
    · rfl
  rcases conv with h | h | h
  · simp only [paramState, h]
    have fixed : paramState.fixed prm .readOnly = .readOnly := by
      unfold paramState.fixed
      split
      · next eq => exact absurd eq (plain _ _)
      · rfl
    simp [ScalarAccess, fixed] <;> rfl
  all_goals simp [paramState, h, ScalarAccess, held] <;> rfl

/-- The checker's state of a scalar parameter. -/
theorem paramState_scalar {prm : Param} (param : scalarParam prm = true) :
    (paramState prm).name = prm.name ∧ (paramState prm).ty = prm.ty ∧
      ScalarAccess (paramState prm).access ∧
      ((paramState prm).access == .owned) = (prm.conv == .owned) ∧
      (paramState prm).uninit = [] ∧ (paramState prm).held = [[]] :=
  paramState_ordinary (by rcases (scalarParam_parts param).2 with h | h <;> rw [h] <;> exact nofun)
    (scalarParam_parts param).1

/-- A function starts with its parameters, listed in the reverse of their
order. -/
theorem funStart_names (prog : Program) (fd : FunDecl) (phase : Phase) :
    (funStart prog fd phase).vars.map VarState.name = (fd.params.map Param.name).reverse := by
  simp only [funStart]
  exact bodyStates_names prog fd

/-- No variable at the start of a function has the name of the mark, when
no parameter has it. -/
theorem funStart_unmarked {prog : Program} {fd : FunDecl} (phase : Phase)
    (unmarked : ∀ p ∈ fd.params, p.name ≠ frameMark.1) : ∀ v ∈ (funStart prog fd phase).vars, v.name ≠ frameMark.1 := by
  intro v mem eq
  have named := List.mem_map_of_mem (f := VarState.name) mem
  rw [funStart_names, List.mem_reverse] at named
  obtain ⟨p, hp, same⟩ := List.mem_map.mp named
  exact unmarked p hp (same.trans eq)

/-- The checker's state of a struct parameter. -/
theorem paramState_struct {prog : Program} {prm : Param} (param : structParam prog prm = true) :
    (paramState prm).name = prm.name ∧ (paramState prm).ty = prm.ty ∧
      (paramState prm).access = .readOnly ∧ ((paramState prm).access == .owned) = (prm.conv == .owned) := by
  have conv := (passedByValue_struct param).2
  have ro := Check.paramState_read conv fun u k eq => by simp [structParam, eq] at param
  refine ⟨Check.paramState_name prm, Check.paramState_ty prm, ro, ?_⟩
  rw [ro, conv]
  rfl

/-- The names of the variables that a call binds are its parameters'. -/
theorem ParamCellsAt.names {parts} {params : List Param} {store : Array Value} {env : Env}
    (cells : ParamCellsAt parts prog params store env) : env.map Prod.fst = params.map Param.name := by
  apply List.ext_getElem (by simp [cells.length])
  intro i h1 h2
  have lt : i < (params.zip env).length := by simp [List.length_zip, cells.length] at h1 ⊢; omega
  have mem := List.getElem_mem (l := params.zip env) lt
  simp only [List.getElem_zip] at mem
  simpa using (cells.cells _ _ mem).1

/-- No parameter of a call is a view. -/
theorem ParamCellsAt.noView {parts} {prog : Program} {params : List Param} {store : Array Value} {env : Env}
    (cells : ParamCellsAt parts prog params store env) {prm : Param} (mem : prm ∈ params) (u : Ty) (k : ViewAccess) :
    prm.ty ≠ .listIter u (.view k) := by
  obtain ⟨b, hb⟩ := exists_zip_of_mem_left cells.length.symm mem
  obtain ⟨-, _, _, -, -, whole, -⟩ := cells.cells prm b hb
  exact whole.noView u k

/-- No parameter of a call is an iterator over a list. -/
theorem ParamCellsAt.noIter {parts} {prog : Program} {params : List Param} {store : Array Value} {env : Env}
    (cells : ParamCellsAt parts prog params store env) {prm : Param} (mem : prm ∈ params) (u : Ty) (k : ListTraversal) :
    prm.ty ≠ .listIter u k := by
  obtain ⟨b, hb⟩ := exists_zip_of_mem_left cells.length.symm mem
  obtain ⟨-, _, _, -, -, whole, -⟩ := cells.cells prm b hb
  exact whole.noIter u k

/-- The ordinary parameter bindings, including lists at the roots of
cells and structs borrowed at paths, form the frame at body entry. -/
theorem ParamCellsAt.frameOf {parts} {fd : FunDecl} {store : Array Value} {env : Env} (phase : Phase)
    (cells : ParamCellsAt parts prog fd.params store env)
    (ordinary : ∀ p ∈ fd.params, p.conv = .read ∨ p.conv = .owned ∨ p.conv = .mutable)
    (borrow : ∀ p ∈ fd.params, ∀ S, p.ty = .struct S → StructBorrow parts p)
    (distinct : (fd.params.map Param.name).Nodup) (noDeinit : NoDeinit prog) (structs : PlainStructs prog) :
    ScalarFrameAt parts prog store (funStart prog fd phase).vars env := by
  have notOut : ∀ prm ∈ fd.params, prm.conv ≠ .out := by
    intro prm mem
    rcases ordinary prm mem with h | h | h <;> simp [h]
  have bs := bodyStates_of_no_out prog fd notOut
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
    (paramState_ordinary (cells.noView mem) (ordinary prm mem)).2.2.1
  have plain : ∀ v ∈ fd.params.reverse.map paramState, ¬ v.access matches .alias .. := fun v mem => by
    obtain ⟨prm, hp, rfl⟩ := List.mem_map.mp mem
    rcases access prm (List.mem_reverse.mp hp) with h | h | h <;> rw [h] <;> simp
  have entry : ∀ prm ∈ fd.params, ∀ a, env.lookup (paramState prm).name = some a →
      ∃ c, (prm, c) ∈ fd.params.zip env ∧ c.1 = prm.name ∧ c.2 = a := fun prm hp a la => by
    obtain ⟨c, hc⟩ := exists_zip_of_mem_left cells.length.symm hp
    obtain ⟨name, -⟩ := cells.cells prm c hc
    rw [Check.paramState_name, ← name, lookup_of_mem envDistinct (List.of_mem_zip hc).2] at la
    exact ⟨c, hc, name, Option.some.inj la⟩
  refine ⟨by rw [cells.named]; exact perm, nodup, fun v mem _ => ?_, fun v mem free => ?_, ?_, RefFrame.start plain env,
    PositionalRooted.start plain, fun b mem => ?_, fun x b at_ => by rw [cells.named] at at_; exact at_, noDeinit, structs⟩
  · obtain ⟨prm, hp, rfl⟩ := List.mem_map.mp mem
    have hp := List.mem_reverse.mp hp
    obtain ⟨b, hb⟩ := exists_zip_of_mem_left cells.length.symm hp
    obtain ⟨name, r, w, binding, part, typed, root⟩ := cells.cells prm b hb
    have found := lookup_of_mem envDistinct (List.of_mem_zip hb).2
    obtain ⟨vname, vty, access, owned, _, held⟩ := paramState_ordinary (cells.noView hp) (ordinary prm hp)
    refine ⟨r, w, ?_, part, ?_⟩
    · exact ⟨some prm.conv, by rw [vname, ← name, found, binding]; simp [partBinding, vty, owned]⟩
    by_cases localRoot : r.path = [] ∧ ¬ ∃ S, prm.ty = .struct S
    · obtain ⟨atRoot, struct⟩ := localRoot
      have value : LocalValue (paramState prm).ty w := by
        rw [vty]
        rcases typed with typed | ⟨-, typed⟩
        · generalize prm.ty = t at typed struct ⊢
          cases typed with
          | scalar h => exact .scalar h
          | struct => exact absurd ⟨_, rfl⟩ struct
        · exact typed
      exact .inl ⟨atRoot, .filled access value (by simp [held, initialized])⟩
    have loan : StructBorrow parts prm ∧ WholeValue prog prm.ty w ∧ StructRoot store r := by
      rcases root with atRoot | ⟨kind, noList, sroot⟩
      · obtain ⟨S, hS⟩ := Classical.byContradiction fun noStruct => localRoot ⟨atRoot, noStruct⟩
        have whole := typed.whole (by simp [hS])
        exact ⟨borrow prm hp S hS, whole, .ofRoot atRoot part (hS ▸ whole)⟩
      · exact ⟨kind, typed.whole noList, sroot⟩
    refine .inr ⟨⟨?_, vty ▸ loan.2.1⟩, loan.2.2⟩
    rcases loan.1 with ⟨read, ty⟩ | ⟨enabled, writable⟩
    · exact .inl ⟨Check.paramState_read read (cells.noIter hp), vty ▸ ty⟩
    · exact .inr ⟨enabled, Check.paramState_mutable writable (cells.noView hp)⟩
  · obtain ⟨prm, hp, rfl⟩ := List.mem_map.mp mem
    exact absurd (access prm (List.mem_reverse.mp hp)) free
  · intro v hv w hw ne a b la lb _ _ over
    obtain ⟨prm, hp, rfl⟩ := List.mem_map.mp hv
    obtain ⟨prm', hp', rfl⟩ := List.mem_map.mp hw
    obtain ⟨c, hc, name, rfl⟩ := entry prm (List.mem_reverse.mp hp) a la
    obtain ⟨c', hc', name', rfl⟩ := entry prm' (List.mem_reverse.mp hp') b lb
    have names : c.1 ≠ c'.1 := by rw [name, name']; simpa [Check.paramState_name] using ne
    obtain ⟨r, r'⟩ := cells.apart prm c hc prm' c' hc' names over
    exact ⟨Check.paramState_read r (cells.noIter (List.mem_reverse.mp hp)),
      Check.paramState_read r' (cells.noIter (List.mem_reverse.mp hp'))⟩
  · obtain ⟨q, hq⟩ := exists_zip_of_mem cells.length (mem_of_named mem)
    obtain ⟨-, r, w, binding, part, -⟩ := cells.cells q b hq
    rw [binding]
    exact partAt_lt part

/-- The variables that a call binds to scalar and struct parameters of
distinct names agree with the checker's start of the function. -/
theorem ParamCells.frame {fd : FunDecl} {store : Array Value} {env : Env} (phase : Phase)
    (cells : ParamCells prog fd.params store env)
    (params : ∀ prm ∈ fd.params, scalarParam prm = true ∨ structParam prog prm = true)
    (distinct : (fd.params.map Param.name).Nodup) (noDeinit : NoDeinit prog) (structs : PlainStructs prog) :
    ScalarFrame prog store (funStart prog fd phase).vars env := by
  refine cells.frameOf phase ?_ ?_ distinct noDeinit structs
  · intro p hp
    rcases params p hp with scalar | struct
    · exact (scalarParam_parts scalar).1
    · exact .inl (passedByValue_struct struct).2
  · intro p hp S ty
    rcases params p hp with scalar | struct
    · rcases (scalarParam_parts scalar).2 with h | h <;> rw [ty] at h <;> cases h
    · exact .inl ⟨(passedByValue_struct struct).2, S, ty⟩

end MojoGrimoire.Soundness
