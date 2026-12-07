import MojoGrimoire.Soundness.CheckFunctions
import MojoGrimoire.Soundness.RunMain
import MojoGrimoire.Soundness.ScalarBlockCheck
import MojoGrimoire.Soundness.ScalarCleanup
import MojoGrimoire.Soundness.ScalarEntry
import MojoGrimoire.Soundness.Source

/-!
Soundness for programs of functions with list locals, and so for
programs of scalar functions. Each accepted program runs its `main`,
found among any number of functions, which take `Int` and `Bool`
parameters by `read`, `var` or `mut` and may declare `List[Int]` and
`List[Bool]` locals, on the actual elaborator and interpreter at every
fuel and available stack depth. A body may call any of the functions,
itself included, with scalar arguments, whatever their names, and the
standard library's `len` of an `Int` or of a list local. The program may
declare structs too, with no destructor, which elaboration leaves as they
are, but no call in a function body runs their code. The body of
every function, run from variables that bind its parameters to cells of
their own, the caller's for a `mut` parameter, is safe at some fuel when every function is safe at less
fuel, and induction on fuel makes every function safe at every fuel. The
flow check of a function, from the frame of its parameters, supplies the
frame of its body and its final locals to the interpreter's function-exit
cleanup, and a `return` cleans up the locals itself. The type phase's missing-return rule makes a body
that reaches its end belong to a function returning `None`.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Elab MojoGrimoire.Interp

/-- The parameters of every function of a source program have ordinary names. -/
theorem sourceParams_of_fun (p : SourceProgram) {fd : FunDecl} (mem : fd ∈ p.core.funs) :
    ∀ prm ∈ fd.params, isTempName prm.name = false := by
  have source := List.all_eq_true.mp (Bool.and_eq_true_iff.mp p.source).1 fd mem
  simp only [FunDecl.sourceSyntax, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at source
  exact fun prm mem => (source.1.1.2 prm mem).1

/-- The checker's state of a scalar parameter. -/
theorem paramState_scalar {prm : Param} (param : scalarParam prm = true) :
    (paramState prm).name = prm.name ∧ (paramState prm).ty = prm.ty ∧
      ScalarAccess (paramState prm).access ∧
      ((paramState prm).access == .owned) = (prm.conv == .owned) ∧
      (paramState prm).uninit = [] ∧ (paramState prm).held = [[]] := by
  rcases (scalarParam_parts param).1 with h | h | h <;> simp [paramState, h, ScalarAccess] <;> rfl

/-- A function starts with its parameters, listed in the reverse of their
order. -/
theorem funStart_names (fd : FunDecl) (phase : Phase) :
    (funStart fd phase).vars.map VarState.name = (fd.params.map Param.name).reverse := by
  simp only [funStart, bodyStates, List.map_map, List.map_reverse]
  congr 1
  apply List.map_congr_left
  intro prm _
  cases c : prm.conv <;> simp [c, paramState, outSelfState] <;> split <;> rfl

/-- A function with scalar parameters of distinct ordinary names, none
named like one of its list variables `L`, starts with scalar variables. -/
theorem funStart_scalarVars {L : List Name} {fd : FunDecl} (phase : Phase)
    (params : ∀ prm ∈ fd.params, scalarParam prm = true)
    (out : ∀ prm ∈ fd.params, prm.name ∉ L)
    (ordinary : ∀ prm ∈ fd.params, isTempName prm.name = false)
    (distinct : (fd.params.map Param.name).Nodup) : ScalarVars L (funStart fd phase).vars := by
  have notOut : ∀ prm ∈ fd.params, prm.conv ≠ .out := by
    intro prm mem h
    have hc := (Bool.and_eq_true_iff.mp (params prm mem)).1
    rw [h] at hc
    simp at hc
  have bs := bodyStates_of_no_out fd notOut
  have names : ((fd.params.reverse.map paramState).map VarState.name) = (fd.params.map Param.name).reverse := by
    simpa [funStart, bs] using funStart_names fd phase
  simp only [funStart, bs]
  refine ⟨fun v mem => ?_, fun v mem => ?_, ?_⟩
  · obtain ⟨prm, hp, rfl⟩ := List.mem_map.mp mem
    have hp := List.mem_reverse.mp hp
    obtain ⟨name, ty, access, -⟩ := paramState_scalar (params prm hp)
    exact ⟨access, .inl ⟨name ▸ out prm hp, ty ▸ (scalarParam_parts (params prm hp)).2⟩⟩
  · obtain ⟨prm, hp, rfl⟩ := List.mem_map.mp mem
    have hp := List.mem_reverse.mp hp
    rw [(paramState_scalar (params prm hp)).1]
    exact ordinary prm hp
  · rw [names]
    exact (List.reverse_perm _).nodup_iff.mpr distinct

/-- The names of the variables that a call binds are its parameters'. -/
theorem ParamCells.names {params : List Param} {store : Array Value} {env : Env}
    (cells : ParamCells params store env) : env.map Prod.fst = params.map Param.name := by
  apply List.ext_getElem (by simp [cells.length])
  intro i h1 h2
  have lt : i < (params.zip env).length := by simp [List.length_zip, cells.length] at h1 ⊢; omega
  have mem := List.getElem_mem (l := params.zip env) lt
  simp only [List.getElem_zip] at mem
  simpa using (cells.cells _ _ mem).1

/-- The variables that a call binds to scalar parameters of distinct
names agree with the checker's start of the function. -/
theorem ParamCells.frame {fd : FunDecl} {store : Array Value} {env : Env} (phase : Phase)
    (cells : ParamCells fd.params store env) (params : ∀ prm ∈ fd.params, scalarParam prm = true)
    (distinct : (fd.params.map Param.name).Nodup) :
    ScalarFrame store (funStart fd phase).vars env := by
  have notOut : ∀ prm ∈ fd.params, prm.conv ≠ .out := by
    intro prm mem h
    have hc := (Bool.and_eq_true_iff.mp (params prm mem)).1
    rw [h] at hc
    simp at hc
  have bs := bodyStates_of_no_out fd notOut
  have names : ((fd.params.reverse.map paramState).map VarState.name) = (fd.params.map Param.name).reverse := by
    simpa [funStart, bs] using funStart_names fd phase
  simp only [funStart, bs]
  have envNames := cells.names
  have envDistinct : (env.map Prod.fst).Nodup := envNames ▸ distinct
  have perm : ((fd.params.reverse.map paramState).map VarState.name).Perm (env.map Prod.fst) := by
    rw [names, envNames]
    exact List.reverse_perm _
  have nodup : ((fd.params.reverse.map paramState).map VarState.name).Nodup := by
    rw [names]
    exact (List.reverse_perm _).nodup_iff.mpr distinct
  refine ⟨perm, nodup, fun v mem => ?_, cells.apart, fun b mem => ?_⟩
  · obtain ⟨prm, hp, rfl⟩ := List.mem_map.mp mem
    have hp := List.mem_reverse.mp hp
    obtain ⟨b, hb⟩ := exists_zip_of_mem_left cells.length.symm hp
    obtain ⟨name, loc, w, binding, slot, typed⟩ := cells.cells prm b hb
    obtain ⟨vname, vty, access, owned, uninit, held⟩ := paramState_scalar (params prm hp)
    have found := lookup_of_mem envDistinct (List.of_mem_zip hb).2
    refine ⟨loc, w, ?_, slot, ⟨access, .inl (vty ▸ (scalarParam_parts (params prm hp)).2),
      .inr (.scalar (vty ▸ typed)), fun _ => .scalar (vty ▸ typed), fun h => by simp [held, initialized] at h,
      fun _ => vty ▸ typed⟩⟩
    rw [vname, ← name, found, binding]
    simp [varBinding, vty, owned]
  · obtain ⟨q, hq⟩ := exists_zip_of_mem cells.length mem
    obtain ⟨-, loc, w, binding, slot, -⟩ := cells.cells q b hq
    rw [binding]
    exact (getElem?_eq_some_iff.mp slot).choose

/-- The body of every function of an accepted program of the fragment,
run from variables that bind its parameters to cells of their own, is
safe at a fuel when every function is safe with less fuel. It gives back a
value of the function's result type and changes no cell but those of its
parameters and the ones it allocates. A body that reaches its end returns
nothing, which the missing-return rule allows only in a function
returning `None`. -/
theorem listBodyRuns (p : SourceProgram) (fragment : ListFunctions p.core)
    (accepted : checkProgram p.core = .ok ()) {fd : FunDecl} (mem : fd ∈ p.core.funs)
    (fuel : Nat) (m : Machine) (env : Env) (cells : ParamCells fd.params m.store env)
    (calls : SafeCalls p.core fuel) :
    Executes (runBody p.core fuel fd.origin.isSome env fd.body) m
      (fun r store => Returns fd.result r ∧ Confined env env m.store store ∧ Borrowed env store) := by
  obtain ⟨params, out, origin, body⟩ := listFun_parts (fragment.2 fd mem).1
  have free := (fragment.2 fd mem).2
  have distinct := accepted_params_distinct accepted mem
  have ordinary := sourceParams_of_fun p mem
  obtain ⟨after, flow⟩ := accepted_fun_block accepted mem
  obtain ⟨typeAfter, typeFlow, noMissing⟩ := accepted_fun_ends accepted mem
  have source := sourceBlock_of_fun p mem
  have checked := checkedBlockRun fd.body fragment origin params (s := funStart fd .flow)
    ⟨.inl rfl, rfl⟩ (funStart_scalarVars .flow params out ordinary distinct) free body source flow
  have typeChecked := checkedBlockRun fd.body fragment origin params (s := funStart fd .type)
    ⟨.inr rfl, rfl⟩ (funStart_scalarVars .type params out ordinary distinct) free body source typeFlow
  have noneResult : after.live = true → fd.result = .noneType := fun live => by
    rw [checked.live] at live
    exact noMissing (typeChecked.live.trans live)
  have block : ∀ n, fuel = n + 1 → Executes (execBlock p.core n false env fd.body) m
      (fun env' store => after.live = true ∧
        ScopePost (funStart fd .flow).vars after.vars env m.store env' store)
      (ReturnPost fd.result env m.store) := fun n eq =>
    checked.run ⟨rfl, rfl⟩ n env m (calls.mono (by omega)) (cells.frame .flow params distinct)
  have runs := runBody_of_block (done := fun store => fd.result = .noneType ∧
      Confined env env m.store store ∧ Borrowed env store)
    fuel block fun n env' s _ ⟨live, done⟩ =>
      (destroyOwnedScalar done.frame p.core n).weaken fun _ store ⟨cleanup, cleaned⟩ => by
        obtain ⟨new, eq, -⟩ := done.locals
        exact ⟨noneResult live, (done.confined.trans cleaned).scope, (eq ▸ cleanup.borrowed).suffix⟩
  simp only [origin, Option.isSome_none]
  refine runs.weaken fun r store result => ?_
  rcases result with ⟨rfl, none, confined, borrowed⟩ | ⟨returns, confined, borrowed⟩
  · exact ⟨⟨.none, rfl, .inl ⟨rfl, none⟩⟩, confined, borrowed⟩
  · exact ⟨returns, confined.scope, borrowed⟩

/-- Every function of an accepted program of the fragment is safe to
call at every fuel. -/
theorem listSafeCalls (p : SourceProgram) (fragment : ListFunctions p.core)
    (accepted : checkProgram p.core = .ok ()) (fuel : Nat) : SafeCalls p.core fuel := by
  induction fuel with
  | zero => intro _ _ n lt; omega
  | succ k ih =>
    intro fd mem n lt m env cells
    exact listBodyRuns p fragment accepted mem n m env cells (ih.mono (Nat.lt_succ_iff.mp lt))

/-- Every program of the fragment is sound for every interpreter fuel and
stack depth. -/
theorem runListFunctions (p : SourceProgram) (fragment : ListFunctions p.core)
    (accepted : checkProgram p.core = .ok ()) (fuel depth : Nat) :
    Allowed (runMain (elaborateSource p).core fuel depth) := by
  change Allowed (runMain (elabProgram p.core) fuel depth)
  rw [elabProgram_list_source p fragment]
  obtain ⟨fd, found, mem⟩ := accepted_main accepted
  exact runMain_of_body found (accepted_main_params accepted found) (returned := fun _ _ => True)
    (fun n m _ => (listBodyRuns p fragment accepted mem n m []
      (accepted_main_params accepted found ▸ ParamCells.nil _)
      (listSafeCalls p fragment accepted n)).weaken fun _ _ _ => True.intro) fuel depth

/-- The fragment of functions with list locals is an instance of the
whole-language source soundness statement. -/
theorem soundListFunctions : SoundOnSource ListFunctions :=
  fun p fragment accepted fuel => runListFunctions p fragment accepted fuel _

/-- The fragment of scalar functions is an instance of the whole-language
source soundness statement. -/
theorem soundScalarFunctions : SoundOnSource ScalarFunctions :=
  fun p fragment accepted fuel => runListFunctions p fragment.lists accepted fuel _

end MojoGrimoire.Soundness
