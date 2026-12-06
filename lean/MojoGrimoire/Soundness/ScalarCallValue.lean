import MojoGrimoire.Soundness.RunMain
import MojoGrimoire.Soundness.ScalarLogic
import MojoGrimoire.Soundness.ScalarBind

/-!
A call of a function with scalar parameters evaluates its arguments in
order, reads them into values or, for `mut` parameters, locates the
variables passed, binds each parameter to its cell, runs the body of the
function from those variables with less fuel, and gives back what the
body returns: a value of the function's result type, or nothing when the
call is a statement, which destroys the value. The cells of `read` and
`var` parameters lie past every cell of the caller, and those of `mut`
parameters are cells of distinct variables of the caller, so, when every
function is safe to call with less fuel, the call, once its arguments are
evaluated, changes the caller's cells only in those of the variables
passed `mut`, each from a scalar of the parameter's type to another. The same call is a value, an operand and a result
of an expression.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- Destroying `None` changes nothing. -/
theorem destroy_none (prog : Program) (fuel : Nat) (m : Machine) :
    Executes (destroy prog fuel .none) m (fun _ store => store = m.store) := by
  cases fuel with
  | zero => exact Executes.out _ _
  | succ n =>
    rw [destroy.eq_def]
    change Executes (nested 3 (pure ())) m _
    exact Executes.nested 3 (Executes.pure (a := ()) rfl)

/-- Destroying a value that a function returns changes nothing. -/
theorem destroy_returned {t : Ty} {r : Result} (typed : Returns t r) (prog : Program) (fuel : Nat)
    (m : Machine) : Executes (destroy prog fuel r.owned) m (fun _ store => store = m.store) := by
  obtain ⟨v, rfl, none | scalar⟩ := typed
  · rw [none.1]
    exact destroy_none prog fuel m
  · exact (destroyScalar scalar prog fuel m).executes.weaken fun _ _ h => h.2

/-- What a call to a function with scalar parameters makes for its
evaluated arguments: nothing, since each is passed by value or is a
variable's own cell. -/
theorem madeBy_scalar {env : Env} {store : Array Value} {params : List Param} {ps : List Pending}
    (length : ps.length = params.length)
    (pending : ∀ prm p, (prm, p) ∈ params.zip ps → PendingAt env store prm p) (k : Nat) :
    madeBy k [] ps = [] := by
  have shape (p) (mem : p ∈ ps) : (∃ o, p = .copy o) ∨ (∃ o, p = .load o) ∨
      (∃ v, p = .arg (.value v)) ∨ ∃ r, p = .arg (.place r) := by
    obtain ⟨prm, hp⟩ := exists_zip_of_mem length mem
    exact (pending prm p hp).shape
  unfold madeBy
  simp only [List.getElem?_nil, Option.getD_none, List.map_nil, List.nil_append,
    List.append_eq_nil_iff, List.flatMap_eq_nil_iff, List.filterMap_eq_nil_iff]
  refine ⟨fun j _ => ?_, fun ⟨p, i⟩ mem => ?_⟩
  · cases hj : ps[j]? with
    | none => rfl
    | some p =>
      rcases shape p (List.mem_of_getElem? hj) with ⟨o, rfl⟩ | ⟨o, rfl⟩ | ⟨v, rfl⟩ | ⟨r, rfl⟩ <;> rfl
  · rcases shape p (List.fst_mem_of_mem_zipIdx mem) with ⟨o, rfl⟩ | ⟨o, rfl⟩ | ⟨v, rfl⟩ | ⟨r, rfl⟩ <;> rfl

/-- The variables of `env` that the arguments `args` pass to the `mut`
parameters among `params`. -/
def mutBindings (env : Env) (args : List Expr) (params : List Param) : Env :=
  env.filter fun b => (mutNames args params).contains b.1

/-- Every variable a call passes `mut` is bound in the caller's frame. -/
theorem mutNames_bound {prog : Program} {vars : List VarState} {env : Env} {store : Array Value}
    {fd : FunDecl} {args : List Expr} (argsRun : ArgsRun prog vars env fd args)
    (frame : ScalarFrame store vars env) {x : Name} (mem : x ∈ mutNames args fd.params) :
    ∃ b, env.lookup x = some b := by
  obtain ⟨prm, hp⟩ := mem_mutNames mem
  generalize hty : prm.ty = t
  have typed := argsRun.typed _ _ hp
  rw [hty] at typed
  cases typed with
  | var found =>
    have name : _ = x := eq_of_beq (List.find?_some (p := fun v : VarState => v.name == x) found)
    obtain ⟨loc, w, lookup, -⟩ := frame.lookup (List.mem_of_find?_eq_some found)
    exact ⟨_, name ▸ lookup⟩

/-- The cells that a call passes by reference to `mut` parameters are
pairwise distinct: the call passes distinct variables, and distinct
variables of a frame have distinct cells. -/
theorem argLocs_nodup {prog : Program} {vars : List VarState} {env : Env} {store : Array Value}
    {fd : FunDecl} {args : List Expr} (argsRun : ArgsRun prog vars env fd args)
    (frame : ScalarFrame store vars env) :
    ((mutNames args fd.params).map (cellOf env)).Nodup := by
  refine nodup_map_on (fun x hx y hy same => ?_) argsRun.exclusive
  obtain ⟨bx, lx⟩ := mutNames_bound argsRun frame hx
  obtain ⟨by', ly⟩ := mutNames_bound argsRun frame hy
  simp only [cellOf, lx, ly, Option.map_some, Option.getD_some] at same
  by_cases ne : x = y
  · exact ne
  · exact absurd same (apart_of_mem frame.apart (lookup_mem lx) (lookup_mem ly) ne)

/-- The variables a call passes `mut` are variables of the caller. -/
theorem mutBindings_sub (env : Env) (args : List Expr) (params : List Param) :
    ∀ b ∈ mutBindings env args params, b ∈ env :=
  fun _ mem => (List.mem_filter.mp mem).1

/-- Calling a function with scalar parameters on its evaluated and read
arguments, when every function is safe to call with less fuel, changes,
of the cells of the store it starts from, only those it passes by
reference, which are cells of the variables `passed`: each goes from a
scalar of its parameter's type to another, and every other cell keeps its
contents. The store only grows, and the call gives back a value of the
function's result type, provided `fin` keeps the store. -/
theorem callFun_mut {prog : Program} {fd : FunDecl} {env passed : Env} {as : List Arg}
    {fin : Result → List Arg → EvalM Unit} (s : Machine) (j : Nat) (mem : fd ∈ prog.funs)
    (calls : SafeCalls prog (j + 1)) (lenAs : as.length = fd.params.length)
    (typedAs : ∀ prm a, (prm, a) ∈ fd.params.zip as → ArgAt env s.store prm a)
    (distinct : (argLocs as).Nodup) (named : ∀ loc ∈ argLocs as, ∃ c ∈ passed, c.2.ref.loc = loc)
    (finish : ∀ r (t : Machine), Returns fd.result r →
      Executes (fin r as) t (fun _ store => store = t.store)) :
    Executes (callFun prog j fd as fin) s
      (fun r store => Returns fd.result r ∧ Overwrites passed s.store store) := by
  apply callFun_of_body (bound := fun env' store => ParamCells fd.params store env' ∧
      Overwrites [] s.store store ∧ ∀ b ∈ env', s.store.size ≤ b.2.ref.loc ∨
        (b.2.ref.loc ∈ argLocs as ∧ b.2.owned = false ∧ (∃ c ∈ env, c.2.ref.loc = b.2.ref.loc) ∧
          ∃ w, s.store[b.2.ref.loc]? = some w ∧ ScalarValue b.2.ty w))
    (returned := fun r store => Returns fd.result r ∧ Overwrites passed s.store store) j
  · exact bindParams_scalar s lenAs typedAs distinct
  · rintro n env' t eq ⟨cells, bound, above⟩
    exact (calls fd mem n (by omega) t env' cells).weaken fun _ _ ⟨r, confined, borrowed⟩ =>
      ⟨r, confined.overwrites_bound borrowed (bound.mono (by simp)) fun b mem =>
        (above b mem).imp_right fun h => ⟨h.2.1, named _ h.1, h.2.2.2⟩⟩
  · rintro n r t - ⟨typed, e3⟩
    exact (finish r t typed).weaken fun _ store eq => ⟨typed, eq ▸ e3⟩

/-- A call to a function with scalar parameters, of scalar arguments of
their types, when every function is safe to call with less fuel, first
evaluates its arguments, which overwrite the store for the caller's
variables as any expression does. The call itself then changes only the
cells of the variables it passes `mut` (`callFun_mut`). It gives back a
value of the function's result type, or nothing when it is discarded,
once it destroys that value. -/
theorem evalCall_returns {prog : Program} {vars f fd env m fuel} {args : List Expr} (discard : Bool)
    (callee : ScalarCallee prog f fd) (argsRun : ArgsRun prog vars env fd args)
    (calls : SafeCalls prog fuel) (frame : ScalarFrame m.store vars env) :
    Executes (evalCall prog fuel env (.call f args) [] [] [] discard) m (fun r store =>
      (discard = true → r = .value .none) ∧ (discard = false → Returns fd.result r) ∧
        Overwrites env m.store store) := by
  cases fuel with
  | zero => exact Executes.out _ _
  | succ j =>
    rw [evalCall]
    simp only [findStruct_nil callee.noStructs, callee.found, List.isEmpty_nil, ite_true, List.filter_nil]
    apply Executes.nested 1
    apply (evalArgs_scalar callee.noStructs fd.params args [] j m callee.params argsRun.arity
      argsRun.scalar argsRun.typed argsRun.places argsRun.runs (calls.mono (Nat.le_succ j)) frame).bind
    rintro _ s0 ⟨ps, rfl, len, pending, locs, e0⟩
    apply (loadArgs_scalar callee.params len pending).bind
    rintro as s1 ⟨same, asEq, lenAs, typedAs⟩
    have made := madeBy_scalar len pending 0
    have distinct : (argLocs as).Nodup := by
      rw [asEq, argLocs_map, locs]
      exact argLocs_nodup argsRun frame
    rw [← same] at typedAs
    apply (dropEmptyRead prog j env s1).bindExec
    have start : Overwrites env m.store s1.store := same ▸ e0
    have named (loc : Nat) (inArgs : loc ∈ argLocs as) :
        ∃ c ∈ mutBindings env args fd.params, c.2.ref.loc = loc := by
      rw [asEq, argLocs_map, locs] at inArgs
      obtain ⟨x, hx, eq⟩ := List.mem_map.mp inArgs
      obtain ⟨c, lookup⟩ := mutNames_bound argsRun frame hx
      refine ⟨(x, c), List.mem_filter.mpr ⟨lookup_mem lookup, by simpa using hx⟩, ?_⟩
      rw [← eq]
      simp [cellOf, lookup]
    refine Executes.bind (callFun_mut s1 j callee.mem calls lenAs typedAs distinct named
      fun r t typed => ?_) ?_
    · apply (dropEmptyRead prog j env t).bindExec
      simp only [made, dropMade, List.reverse_nil, pure_bind]
      cases discard
      · exact Executes.pure rfl
      · apply (destroy_returned typed prog j t).bind
        intro _ s5 e5
        exact Executes.pure e5
    · rintro r s3 ⟨typed, e3⟩
      have whole := start.trans (e3.mono (mutBindings_sub env args fd.params))
      apply (dropEmptyRead prog j env s3).bindExec
      obtain ⟨v, rfl, hv⟩ := typed
      cases discard
      · exact Executes.pure ⟨nofun, fun _ => ⟨v, rfl, hv⟩, whole⟩
      · exact Executes.pure ⟨fun _ => rfl, nofun, whole⟩

/-- A call gives back a value of its function's result type and
overwrites only scalars in cells of the caller's variables. -/
theorem evalResult_call {prog : Program} {vars f fd env m fuel} {args : List Expr}
    (callee : ScalarCallee prog f fd) (argsRun : ArgsRun prog vars env fd args)
    (calls : SafeCalls prog fuel) (frame : ScalarFrame m.store vars env) :
    Executes (evalResult prog fuel env (.call f args)) m
      (fun r store => Returns fd.result r ∧ Overwrites env m.store store) := by
  cases fuel with
  | zero => exact Executes.out _ _
  | succ n =>
    rw [evalResult]
    exact ((evalCall_returns false callee argsRun (calls.mono (Nat.le_succ n)) frame).weaken
      fun _ _ ⟨_, typed, grown⟩ => ⟨typed rfl, grown⟩).nested 1

/-- The value, operand and result of a call: a value of its function's
result type, in a store that overwrites only scalars in cells of the
caller's variables. -/
theorem ScalarEvaluation.call {prog : Program} {vars f fd env m fuel} {args : List Expr}
    (callee : ScalarCallee prog f fd) (argsRun : ArgsRun prog vars env fd args)
    (calls : SafeCalls prog fuel) (frame : ScalarFrame m.store vars env) :
    ScalarEvaluation prog fuel env m (.call f args) fd.result := by
  refine ⟨?_, ?_, evalResult_call callee argsRun calls frame⟩
  · cases fuel with
    | zero => exact Executes.out _ _
    | succ n =>
      change Executes (nested 1 (do (← evalResult prog n env (.call f args)).read)) m _
      apply Executes.nested 1
      apply (evalResult_call callee argsRun (calls.mono (Nat.le_succ n)) frame).bind
      rintro _ s ⟨⟨v, rfl, typed⟩, grown⟩
      exact Executes.pure ⟨typed, grown⟩
  · cases fuel with
    | zero => exact Executes.out _ _
    | succ n =>
      have late : Interp.lateCall prog (.call f args) = none := lateCall_nil callee.noStructs _
      unfold evalOperand
      dsimp only
      rw [late]
      apply Executes.nested 1
      apply (evalResult_call callee argsRun (calls.mono (Nat.le_succ n)) frame).bind
      rintro _ s ⟨⟨v, rfl, typed⟩, grown⟩
      exact Executes.pure ⟨.val typed, grown⟩

end MojoGrimoire.Soundness
