import MojoGrimoire.Soundness.InitializerGrammarProof
import MojoGrimoire.Soundness.ScalarParamState
import MojoGrimoire.Soundness.RunMain
import MojoGrimoire.Soundness.ScalarBlockCheck
import MojoGrimoire.Soundness.ScalarCleanup
import MojoGrimoire.Soundness.ScalarEntry
import MojoGrimoire.Soundness.Source

/-!
Soundness for programs of functions with `read` struct parameters and
list locals, and so for programs of scalar functions. Each accepted
program runs its `main`, found among any number of functions, on the
actual elaborator and interpreter at every fuel and available stack
depth. The functions take `Int` and `Bool` parameters by `read`, `var` or
`mut`, and structs by `read`, whose `Int` and `Bool` fields they may read,
and may declare `List[Int]` and `List[Bool]` locals, read their
elements, and change them: assign a whole list or one element, `append`
and `pop`. A body may call any of the functions, itself included, whatever
their names, with scalar arguments and with constructions of
`@fieldwise_init` structs or structs with eligible explicit initializers,
and the standard library's `len` of an `Int` or of a list local. The structs declare no destructor, and elaboration leaves
them as they are.

The body of every function, run from variables that bind its parameters
to cells, the caller's for a `mut` parameter, which two parameters share
only when both are `read`, is safe at some fuel when ordinary functions
and eligible initializers are safe at less fuel. Induction on fuel
establishes both guarantees together. The flow check of a function,
from the frame of its parameters, supplies the frame of its body and its final
locals to the interpreter's function-exit cleanup, and a `return` cleans
up the locals itself. The type phase's missing-return rule makes a body
that reaches its end belong to a function returning `None`.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Elab MojoGrimoire.Interp

variable {prog : Program}

/-- The parameters of every function of a source program have ordinary names. -/
theorem sourceParams_of_fun (p : SourceProgram) {fd : FunDecl} (mem : fd ∈ p.core.funs) :
    ∀ prm ∈ fd.params, isTempName prm.name = false := by
  have source := List.all_eq_true.mp (Bool.and_eq_true_iff.mp p.source).1 fd mem
  simp only [FunDecl.sourceSyntax, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at source
  exact fun prm mem => (source.1.1.2 prm mem).1

/-- A name that no pair of a list starts with is looked up in vain. -/
theorem lookup_absent {n : Name} {β : Type} : ∀ {l : List (Name × β)}, n ∉ l.map Prod.fst → l.lookup n = none
  | [], _ => rfl
  | (k, v) :: rest, out => by
    have ne : (n == k) = false := by
      simp only [beq_eq_false_iff_ne]
      exact fun eq => out (by simp [eq])
    simp only [List.lookup, ne]
    exact lookup_absent fun h => out (List.mem_cons_of_mem _ h)

/-- Among parameters of distinct names, the struct parameters name each
struct parameter with its type, and no other parameter. -/
theorem lookup_structParams (prog : Program) : ∀ (ps : List Param), (ps.map Param.name).Nodup →
    ∀ prm ∈ ps, ((ps.filter (structParam prog)).map fun q => (q.name, q.ty)).lookup prm.name =
      if structParam prog prm then some prm.ty else none
  | [], _, _, mem => nomatch mem
  | q :: rest, distinct, prm, mem => by
    obtain ⟨fresh, distinct⟩ := List.nodup_cons.mp distinct
    have absent : ∀ n ∉ rest.map Param.name,
        ((rest.filter (structParam prog)).map fun q => (q.name, q.ty)).lookup n = none := by
      intro n out
      apply lookup_absent
      simp only [List.map_map, List.mem_map, List.mem_filter, not_exists, not_and]
      intro r inRest eq
      exact out (List.mem_map.mpr ⟨r, inRest.1, eq⟩)
    rcases List.mem_cons.mp mem with rfl | inRest
    · by_cases st : structParam prog prm = true
      · simp [st]
      · simp only [List.filter_cons, st, Bool.false_eq_true, ite_false]
        exact absent _ fresh
    · have other : prm.name ≠ q.name := fun eq => fresh (eq ▸ List.mem_map.mpr ⟨prm, inRest, rfl⟩)
      have skip := lookup_structParams prog rest distinct prm inRest
      by_cases st : structParam prog q = true
      · have ne : (prm.name == q.name) = false := by simpa using other
        simp only [List.filter_cons, st, ite_true, List.map_cons, List.lookup, ne]
        exact skip
      · simpa [List.filter_cons, st] using skip

/-- A function with scalar and struct parameters of distinct ordinary
names, none named like one of its list variables `L` or its references
`R`, starts with the variables of the fragment, whose struct parameters
are its own. -/
theorem funStart_scalarVars {prog : Program} {L R : List Name} {fd : FunDecl} (phase : Phase)
    (params : ∀ prm ∈ fd.params, scalarParam prm = true ∨ structParam prog prm = true)
    (out : ∀ prm ∈ fd.params, prm.name ∉ L) (notRef : ∀ prm ∈ fd.params, prm.name ∉ R)
    (ordinary : ∀ prm ∈ fd.params, isTempName prm.name = false)
    (distinct : (fd.params.map Param.name).Nodup) :
    ScalarVars L R (structParams prog fd) (funStart prog fd phase).vars := by
  have notOut : ∀ prm ∈ fd.params, prm.conv ≠ .out := by
    intro prm mem h
    rcases params prm mem with param | param
    · have hc := (Bool.and_eq_true_iff.mp param).1
      rw [h] at hc
      simp at hc
    · have hc := (Bool.and_eq_true_iff.mp param).1
      rw [h] at hc
      simp at hc
  have bs := bodyStates_of_no_out prog fd notOut
  have names : ((fd.params.reverse.map paramState).map VarState.name) = (fd.params.map Param.name).reverse := by
    simpa [funStart, bs] using funStart_names prog fd phase
  simp only [funStart, bs]
  refine ⟨fun v mem => ?_, fun v mem => ?_, ?_⟩
  · obtain ⟨prm, hp, rfl⟩ := List.mem_map.mp mem
    have hp := List.mem_reverse.mp hp
    have found : (structParams prog fd).lookup prm.name = if structParam prog prm then some prm.ty else none :=
      lookup_structParams prog fd.params distinct prm hp
    rcases params prm hp with param | param
    · obtain ⟨name, ty, access, -⟩ := paramState_scalar param
      refine .inl ⟨access, name ▸ notRef prm hp, .inl ⟨?_, .inl ⟨name ▸ out prm hp, ty ▸ (scalarParam_parts param).2⟩⟩⟩
      simp only [structParam_scalar param, Bool.false_eq_true, ite_false] at found
      rw [name]
      exact found
    · obtain ⟨name, ty, readOnly, -⟩ := paramState_struct param
      refine .inl ⟨.inr (.inl readOnly), name ▸ notRef prm hp, .inr ⟨?_, readOnly, ty ▸ structParam_ty param⟩⟩
      simp only [param, ite_true] at found
      rw [name, ty]
      exact found
  · obtain ⟨prm, hp, rfl⟩ := List.mem_map.mp mem
    have hp := List.mem_reverse.mp hp
    have name : (paramState prm).name = prm.name := Check.paramState_name prm
    rw [name]
    exact ordinary prm hp
  · rw [names]
    exact (List.reverse_perm _).nodup_iff.mpr distinct

/-- The body of every function of an accepted program of the fragment,
run from variables that bind its parameters to cells, which two parameters
share only when both are `read`, is safe at a fuel when every function is safe with less fuel. It gives back a
value of the function's result type and changes no cell but those of its
parameters and the ones it allocates. A body that reaches its end returns
nothing, which the missing-return rule allows only in a function
returning `None`. -/
theorem opBodyRuns (p : SourceProgram) (fragment : OpFunctions p.core)
    (accepted : checkProgram p.core = .ok ()) {fd : FunDecl} (mem : fd ∈ p.core.funs)
    (fuel : Nat) (m : Machine) (env : Env) (cells : ParamCells p.core fd.params m.store env)
    (calls : SafeCalls p.core fuel) :
    Executes (runBody p.core fuel fd.origin.isSome env fd.body) m
      (fun r store => Returns fd.result r ∧ Confined env env m.store store ∧ Borrowed p.core env store) := by
  obtain ⟨params, out, origin, resultTy, body⟩ := opFun_parts (fragment.2 fd mem)
  have refs := opFun_refs (fragment.2 fd mem)
  have argParams : ∀ prm ∈ fd.params, ArgParam p.core prm := fun prm hp =>
    (params prm hp).elim ArgParam.scalar ArgParam.struct
  have result : ValueTy fd.result := by rcases resultTy with h | h | h <;> simp [ValueTy, h]
  have distinct := accepted_params_distinct accepted mem
  have ordinary := sourceParams_of_fun p mem
  obtain ⟨after, flow⟩ := accepted_fun_block accepted mem
  obtain ⟨typeAfter, typeFlow, noMissing⟩ := accepted_fun_ends accepted mem
  have source := sourceBlock_of_fun p mem
  have checked := checkedBlockRun fd.body fragment origin argParams result (s := funStart p.core fd .flow)
    ⟨.inl rfl, rfl⟩ (funStart_scalarVars .flow params out refs ordinary distinct) body source flow
  have typeChecked := checkedBlockRun fd.body fragment origin argParams result (s := funStart p.core fd .type)
    ⟨.inr rfl, rfl⟩ (funStart_scalarVars .type params out refs ordinary distinct) body source typeFlow
  have noneResult : after.live = true → fd.result = .noneType := fun live => by
    rw [checked.live] at live
    exact noMissing (typeChecked.live.trans live)
  have block : ∀ n, fuel = n + 1 → Executes (execBlock p.core n false env fd.body) m
      (fun env' store => after.live = true ∧
        ScopePost p.core (funStart p.core fd .flow).vars after.vars env m.store env' store)
      (ReturnPost p.core fd.result env m.store) := fun n eq =>
    checked.run ⟨rfl, rfl⟩ n env m (calls.mono (by omega)) (cells.frame .flow params distinct (noDeinit_of fragment.1))
  have runs := runBody_of_block (done := fun store => fd.result = .noneType ∧
      Confined env env m.store store ∧ Borrowed p.core env store)
    fuel block fun n env' s _ ⟨live, done⟩ =>
      (destroyOwnedScalar done.frame n).weaken fun _ store ⟨cleanup, cleaned⟩ => by
        obtain ⟨new, eq, -⟩ := done.locals
        exact ⟨noneResult live, (done.confined.trans cleaned).scope, (eq ▸ cleanup.borrowed).suffix⟩
  simp only [origin, Option.isSome_none]
  refine runs.weaken fun r store result => ?_
  rcases result with ⟨rfl, none, confined, borrowed⟩ | ⟨returns, confined, borrowed⟩
  · exact ⟨⟨.none, rfl, .inl ⟨rfl, none⟩⟩, confined, borrowed⟩
  · exact ⟨returns, confined.scope, borrowed⟩

/-- The same induction on fuel covers ordinary functions and eligible
initializers, including calls from one kind of body into the other. -/
theorem opSafeCalls (p : SourceProgram) (fragment : OpFunctions p.core)
    (accepted : checkProgram p.core = .ok ()) (fuel : Nat) : SafeCalls p.core fuel := by
  induction fuel with
  | zero =>
    refine ⟨accepted, ?_, ?_⟩
    · intro _ _ n lt
      omega
    · intro _ _ _ _ _ n lt
      omega
  | succ k ih =>
    refine ⟨accepted, ?_, ?_⟩
    · intro fd mem n lt m env cells
      exact opBodyRuns p fragment accepted mem n m env cells (ih.mono (Nat.lt_succ_iff.mp lt))
    · intro sd fd found init eligible
      obtain ⟨named, signature, each⟩ := initializerEligible_parts eligible
      exact safeInitializerWrites accepted found init signature named each (noDeinit_of fragment.1)
        (fun _ => ih) (initializerEligible_writes fragment eligible)

/-- For a source program, the joint induction supplies call safety when
the initializer uses ordinary functions of the shared fragment. -/
theorem safeSourceInitializerWrites (program : SourceProgram) {fd : FunDecl} {sd : StructDecl} {params : List Param}
    (ok : checkProgram program.core = .ok ()) (found : findStruct program.core sd.name = some sd)
    (init : sd.init = some fd) (signature : fd.params = ⟨.out, "self", .struct sd.name⟩ :: params)
    (named : fd.name = "__init__")
    (each : ∀ p ∈ params, scalarParam p = true ∨ structParam program.core p = true)
    (noDeinit : NoDeinit program.core)
    (writes : InitializerWrites program.core sd.name params (!sd.fields.isEmpty) fd.body) (fuel : Nat) :
    SafeInitializerBody program.core sd fd fuel :=
  safeInitializerWrites ok found init signature named each noDeinit
    (fun fragment => opSafeCalls program fragment ok (fuel - 1)) writes

/-- Every program of the fragment is sound for every interpreter fuel and
stack depth. -/
theorem runOpFunctions (p : SourceProgram) (fragment : OpFunctions p.core)
    (accepted : checkProgram p.core = .ok ()) (fuel depth : Nat) :
    Allowed (runMain (elaborateSource p).core fuel depth) := by
  change Allowed (runMain (elabProgram p.core) fuel depth)
  rw [elabProgram_struct_source p fragment]
  obtain ⟨fd, found, mem⟩ := accepted_main accepted
  exact runMain_of_body found (accepted_main_params accepted found) (returned := fun _ _ => True)
    (fun n m _ => (opBodyRuns p fragment accepted mem n m []
      (accepted_main_params accepted found ▸ ParamCells.nil _ _)
      (opSafeCalls p fragment accepted n)).weaken fun _ _ _ => True.intro) fuel depth

/-- The fragment of scalar functions is an instance of the whole-language
source soundness statement. -/
theorem soundScalarFunctions : SoundOnSource ScalarFunctions :=
  fun p fragment accepted fuel => runOpFunctions p fragment.lists.ops accepted fuel _

end MojoGrimoire.Soundness
