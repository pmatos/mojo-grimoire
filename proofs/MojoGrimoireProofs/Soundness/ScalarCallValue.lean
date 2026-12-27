import MojoGrimoireProofs.Soundness.MutNames
import MojoGrimoireProofs.Soundness.RunMain
import MojoGrimoireProofs.Soundness.ScalarOrder
import MojoGrimoireProofs.Soundness.RegisterArgs
import MojoGrimoireProofs.Soundness.StructCall
import MojoGrimoireProofs.Soundness.StructArgs
import MojoGrimoireProofs.Check.OperatorNames

/-!
A call evaluates its arguments in order and reads them from the store
the last one leaves. It binds scalar values to fresh cells, borrows
distinct caller cells for mutable scalars, and borrows struct values
from temporaries or places in the caller's store. Read-only struct
borrows may overlap. Given safety at smaller fuel, only the mutable
scalars can change among the caller's cells after argument evaluation.
The call returns a value of the declared type or destroys the result
when the call is a statement.
-/

namespace MojoGrimoire.Soundness

variable {building : Bool}

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- Calling a function on its evaluated and read arguments, when every
function is safe to call with less fuel, changes, of the cells of the
store `base` the caller had before its arguments, only those it passes
mutable, which are cells of the variables `passed`: each goes from a
scalar of its parameter's type to another, and every other cell keeps its
contents. The temporaries it passes lie past `base`, and the function
leaves each whole. The store only grows, and the call gives back a value
of the function's result type, provided `fin` keeps the cells of `base`. -/
theorem callFun_mut {prog : Program} {fd : FunDecl} {env passed : Env} {as : List Arg}
    {fin : Result → List Arg → EvalM Unit} {raised : List Arg → EvalM Unit} (base : Array Value) (s : Machine)
    (j : Nat) (gather : isGather fd.name = false ∧ isCopyMaker fd.name = false ∧ isConstantMaker fd.name = false) (mem : fd ∈ prog.funs)
    (calls : SafeCalls prog (j + 1)) (lenAs : as.length = fd.params.length)
    (typedAs : ∀ prm a, (prm, a) ∈ fd.params.zip as → ArgAt prog env s.store prm a)
    (distinct : (argLocs fd.params as).Nodup) (tempDistinct : (tempLocs as).Nodup)
    (named : ∀ loc ∈ argLocs fd.params as, ∃ c ∈ Soundness.named passed, c.2.ref.loc = loc)
    (grown : Overwrites passed base s.store)
    (above : ∀ l ∈ tempLocs as, base.size ≤ l)
    (allocated : ∀ b ∈ Soundness.named env, b.2.ref.loc < base.size)
    (noOut : ∀ prm ∈ fd.params, prm.conv ≠ .out)
    (noList : ∀ prm ∈ fd.params, ∀ u, prm.ty ≠ .list u)
    (finish : ∀ r (t : Machine), Returns fd.result r → Overwrites passed base t.store →
      (∀ l ∈ tempLocs as, ∃ w ty, t.store[l]? = some w ∧ WholeValue prog ty w) →
      Executes (fin r as) t (fun _ store => Overwrites passed base store)) :
    Executes (callFun prog j fd as fin raised) s
      (fun r store => Returns fd.result r ∧ Overwrites passed base store) := by
  obtain ⟨given, done, reads⟩ := registerArgs_gives noOut typedAs
  apply callFun_of_body (narrow := fun r s post => ⟨post.1.narrow, post.2⟩)
    (bound := fun env' store => ParamCells prog fd.params store env' ∧
      Overwrites [] s.store store ∧
      (∀ q b, (q, b) ∈ fd.params.zip env' → BoundCell s.store fd.params given q b) ∧
      ∀ l ∈ tempLocs as, ∃ b ∈ env', b.2.ref = ⟨l, []⟩ ∧ b.2.owned = false)
    (returned := fun r store => Returns fd.result r ∧ Overwrites passed base store ∧
      ∀ l ∈ tempLocs as, ∃ w ty, store[l]? = some w ∧ WholeValue prog ty w) j gather (by
      rw [List.find?_eq_none]; intro p mem; simp [noOut p mem])
  · have run := bindParams_scalar (j - 1) s noOut (done.length.trans lenAs) done.typed
      (PlacesApart.ofRoots done.typed (done.places.symm ▸ distinct)) (done.temps.symm ▸ tempDistinct)
      fun l hl b hb => Nat.ne_of_lt (Nat.lt_of_lt_of_le (allocated b hb) (above l (done.temps ▸ hl)))
    rw [done.temps] at run
    exact reads.bindExec run
  · rintro n env' t eq ⟨cells, bound, past, temps⟩
    exact (calls.ordinary fd mem n (by omega) t env' cells).weaken fun _ _ ⟨r, confined, borrowed⟩ =>
      ⟨r, confined.overwrites_bound borrowed (grown.trans (bound.mono (by simp))) (fun b mem => by
        obtain ⟨q, hq⟩ := exists_zip_of_mem cells.length (mem_of_named mem)
        rcases (past q b hq).roots done.typed with high | ⟨inArgs, ⟨c, hc, eq⟩, rest⟩ | ⟨inTemps, -⟩ | ⟨-, ⟨s0, fs, held⟩ | ⟨_, _, _, ty, -⟩, d, hd, same⟩
        · exact .inl (Nat.le_trans grown.size high)
        · obtain ⟨owned, root, w, slot, typed⟩ := rest
          have lt : b.2.ref.loc < base.size := eq ▸ allocated c hc
          obtain ⟨w0, slot0, typed0⟩ := grown.back lt slot typed
          exact .inr (.inl ⟨owned, root, named _ (done.places ▸ inArgs), w0, slot0, typed0⟩)
        · exact .inl (above _ (done.temps ▸ inTemps))
        · have lt : b.2.ref.loc < base.size := same ▸ allocated d hd
          rcases grown.cells _ lt with kept | ⟨-, _, _, _, -, now, -, hv⟩
          · exact .inr (.inr ⟨s0, fs, kept.symm.trans held⟩)
          · rw [held] at now
            exact (hv.ne_struct (Option.some.inj now).symm).elim
        · exact absurd ty (noList q (List.of_mem_zip hq).1 _)) (fun b mem => cells.plain b (mem_of_named mem)) (by simp), fun l hl => by
        obtain ⟨b, hb, at_, owned⟩ := temps l hl
        obtain ⟨w, slot, whole⟩ := borrowed b (cells.named.symm ▸ hb) (cells.plain b hb) owned
        rw [at_, partAt_root] at slot
        obtain ⟨q, hq⟩ := exists_zip_of_mem cells.length hb
        obtain ⟨-, _, _, eq, -⟩ := cells.cells q b hq
        exact ⟨w, b.2.ty, slot, whole.whole (by rw [eq]; exact noList q (List.of_mem_zip hq).1)⟩⟩
  · rintro n r t - ⟨typed, e3, temps⟩
    exact (finish r t typed e3 temps).weaken fun _ store h => ⟨typed, h⟩

/-- A call to a function with scalar parameters, or `read` struct ones,
of arguments of their types, when every function is safe to call with less fuel, first
evaluates its arguments, which overwrite the store for the caller's
variables as any expression does. The call itself then changes only the
cells of the variables it passes `mut` (`callFun_mut`). It gives back a
value of the function's result type. When it is discarded, it destroys that
value and gives nothing, unless it may raise. -/
theorem evalCall_returns {prog : Program} {vars f fd env m fuel} {args : List Expr} (discard : Bool)
    (callee : ScalarCallee prog f fd) (argsRun : ArgsRun prog vars env fd args)
    (calls : SafeCalls prog fuel) (frame : ScalarFrame prog m.store vars env building) :
    Executes (evalCall prog fuel env (.call f args) [] [] [] discard) m (fun r store =>
      (discard = true → ∃ t, Returns t r) ∧ (discard = false → Returns fd.result r) ∧
        Overwrites env m.store store) := by
  cases fuel with
  | zero => exact Executes.out _ _
  | succ j =>
    refine RunsAs.executes (callOrder (Q := fun r s => Returns fd.result r ∧ Overwrites env m.store s.store)
      callee.ordinary (findStruct_free callee.ordinary callee.free) callee.found callee.noOut callee.origin
      (evalArgs_typed (setterCallee_ordinary callee.ordinary) callee.ordinary.maker fd.params args [] j m callee.params argsRun.arity
        argsRun.typed argsRun.places argsRun.runs (calls.mono (Nat.le_succ j))
        frame).runs
      ?_ ?_ ?_)
    · rintro qs s ⟨ps, hq, len, pending, -, -⟩ p mem
      simp only [List.reverse_nil, List.map_nil, List.nil_append] at hq
      subst qs
      obtain ⟨prm, hp⟩ := exists_zip_of_mem len mem
      exact (pending prm p hp).loadsTyped (callee.params prm (List.of_mem_zip hp).1)
    · rintro qs s raised ⟨ps, hq, len, pending, locs, e0, tempNodup, tempHigh⟩
      simp only [List.reverse_nil, List.map_nil, List.nil_append] at hq
      subst qs
      have lenAs : (ps.map (pendingValue s.store)).length = fd.params.length := by simp [len]
      have distinct : (argLocs fd.params (ps.map (pendingValue s.store))).Nodup := by
        rw [argLocs_map, locs]
        exact argLocs_nodup argsRun frame
      have named (loc : Nat) (inArgs : loc ∈ argLocs fd.params (ps.map (pendingValue s.store))) :
          ∃ c ∈ named (mutBindings env args fd.params), c.2.ref.loc = loc := by
        rw [argLocs_map, locs] at inArgs
        obtain ⟨x, hx, eq⟩ := List.mem_map.mp inArgs
        obtain ⟨c, lookup, plain⟩ := mutNames_bound argsRun frame hx
        refine ⟨(x, c), mem_named (List.mem_filter.mpr ⟨lookup_mem lookup, by simpa using hx⟩) plain, ?_⟩
        rw [← eq]
        simp [cellOf, lookup]
      have noBackArgs : ∀ a ∈ ps.map (pendingValue s.store), ∀ r back made, a ≠ .tempWith r back made := by
        intro arg ha
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
        obtain ⟨prm, hp⟩ := exists_zip_of_mem len hq
        have held := pending prm q hp
        match q with
        | .arg a => exact fun r back made h => held.noBack r back made (congrArg Pending.arg h)
        | .load o | .copy o | .temp .. | .literal .. | .move p | .mutLate _ _ => exact fun r back made h => by cases h
      rw [← tempLocs_map s.store] at tempNodup tempHigh
      refine (callFun_mut m.store s j callee.gather callee.mem calls lenAs (pendingValues_args (fun prm mem => (callee.params prm mem).imp_right structParam_ty) pending)
        distinct tempNodup (fun l mem => (named l mem).imp fun c h =>
          ⟨mem_named (mutBindings_sub env args fd.params c (mem_of_named h.1)) (by simpa using (List.mem_filter.mp h.1).2), h.2⟩) e0 (fun l mem => (tempHigh l mem).1)
        frame.allocated callee.noOut (fun p hp => notListParam (callee.params p hp))
        fun r t typed e3 temps => ?_).runs.weaken ?_
      · have each : ∀ p ∈ ps, NoPendingTemp p := fun p mem o n _ => by
          obtain ⟨prm, hp⟩ := exists_zip_of_mem len mem
          have := pending prm p hp
          constructor <;> rintro rfl <;> exact this
        refine (callEnd_temps frame.noDeinit each (fun i q hi => ?_) tempNodup noBackArgs
          fun _ => destroy_returned typed prog j t).weaken fun _ store ⟨size, kept⟩ =>
            e3.past size _ (fun l mem => (tempHigh l mem).1) kept
        obtain ⟨prm, hp⟩ := exists_zip_of_mem len (List.mem_of_getElem? hi)
        obtain ⟨-, root, -, -⟩ := pending prm _ hp
        refine ⟨root, temps q.loc (temp_mem_tempLocs (k := i) ?_)⟩
        simp [hi, pendingValue]
      · rintro r s' ⟨typed, e3⟩
        exact ⟨typed, e3⟩
    · rintro r s ⟨⟨v, rfl, hv⟩, grown⟩
      cases discard
      · exact ⟨nofun, fun _ => ⟨v, rfl, hv⟩, grown⟩
      · refine ⟨fun _ => ?_, nofun, grown⟩
        generalize diesFirst prog env (.call f args) = dies
        cases dies
        · exact ⟨_, v, rfl, hv⟩
        · exact ⟨.noneType, .none, rfl, .inl ⟨rfl, rfl⟩⟩

/-- A function of the library does not raise, so nothing keeps a result that no one reads. -/
theorem diesFirst_library {prog : Program} {f : Name} (ordinary : Check.OrdinaryCallee f) (free : structFree prog f = true)
    (builtin : findCallee prog f = none) (env : Env) (args : List Expr) : diesFirst prog env (.call f args) = true := by
  have found : findFun prog f = none := by
    cases found : findFun prog f with
    | none => rfl
    | some fd => simp [findCallee, found] at builtin
  simp [diesFirst, raisesAtTop, found, ordinary.struct, findStruct_free ordinary free]

/-- A call of the library that made nothing ends with no change: a
discarded result, a scalar or `None`, dies with no call. -/
theorem finishReturned {t : Ty} {r : Result} (typed : Returns t r) (prog : Program) (n : Nat) (env : Env)
    (discard : Bool) (m : Machine) :
    Executes (Interp.finishCall (destroy prog n) (dropAll prog n env) [] [] discard ⟨[], []⟩ [] 0 [] (pure r.owned) []) m
      (fun _ store => store = m.store) := by
  unfold Interp.finishCall
  apply (dropEmptyRead prog n env m).bindExec
  have rest (u : Machine) (same : u.store = m.store) : Executes (do
      dropMade (destroy prog n) (dropAll prog n env [·]) [] (madeBy 0 ⟨[], []⟩ [])
      dropAll prog n env []
      writeBacks (destroy prog n) (inTurn (turnsAfter 0 []) [])) u (fun _ store => store = m.store) :=
    ((dropEmptyRead prog n env u).bind (ReadOnly.pure () u)).executes.weaken fun _ _ h => h.2.trans same
  cases discard with
  | false => exact rest m rfl
  | true => exact (destroy_returned typed prog n m).bind fun _ u same => rest u same

/-- The end of such a call that gives nothing. -/
theorem finishNone (prog : Program) (n : Nat) (env : Env) (discard : Bool) (m : Machine) :
    Executes (Interp.finishCall (destroy prog n) (dropAll prog n env) [] [] discard ⟨[], []⟩ [] 0 [] (pure .none) []) m
      (fun _ store => store = m.store) :=
  finishReturned (t := .noneType) (r := .value .none) ⟨_, rfl, .inl ⟨rfl, rfl⟩⟩ prog n env discard m

/-- The body-entering step of evaluation. At every positive call
budget admitted by the context, the call gives a result meeting
`returns` and respects the caller's field permissions. -/
def CallRunsAt (prog : Program) (ctx : EvalContext prog) (vars : List VarState) (env : Env)
    (f : Name) (args : List Expr) (returns : Result → Prop) : Prop :=
  ∀ ⦃building : Bool⦄ (n : Nat) (m : Machine), ctx.ready (n + 1) →
    ScalarFrameAt ctx.parts prog m.store vars env building →
    Executes (evalCall prog (n + 1) env (.call f args) [] [] [] false) m
      (fun r store => returns r ∧ OverwritesAt ctx.fields env m.store store)

/-- Evaluating a call as a result charges one step before the call
itself. The same rule handles functions and both kinds of construction. -/
theorem evalResult_call {prog env f args fuel m post}
    (step : ∀ n, n + 1 < fuel → Executes (evalCall prog (n + 1) env (.call f args) [] [] [] false) m post) :
    ∀ k ≤ fuel, Executes (evalResult prog k env (.call f args)) m post
  | 0, _ => Executes.out _ _
  | 1, _ => constructResult (by rw [evalCall]; exact Executes.out _ _)
  | n + 2, le => constructResult (step n le)

/-- The value, operand and result of a call, from what it gives at each
fuel: a value of the type `t`, in a store that overwrites only scalars in
cells of the caller's variables. -/
theorem ScalarEvaluation.ofCall {fields : List Ref} {prog : Program} {f env m fuel t} {args : List Expr}
    (free : structFree prog f = true)
    (step : ∀ n, n + 1 < fuel → Executes (evalCall prog (n + 1) env (.call f args) [] [] [] false) m
      (fun r store => Returns t r ∧ OverwritesAt fields env m.store store)) :
    ScalarEvaluationAt fields prog fuel env m (.call f args) t := by
  have result := evalResult_call step
  refine ⟨?_, ?_, result fuel (Nat.le_refl _)⟩
  · cases fuel with
    | zero => exact Executes.out _ _
    | succ n =>
      rw [evalExpr]
      apply Executes.nested 1
      apply (result n (Nat.le_succ n)).bind
      rintro _ s ⟨⟨v, rfl, typed⟩, grown⟩
      exact Executes.pure ⟨typed, grown⟩
  · cases fuel with
    | zero => exact Executes.out _ _
    | succ n =>
      exact (constructOperand (P := ValueOf t) (lateCall_free free args) rfl
        (result n (Nat.le_succ n))).weaken (by
          rintro _ _ ⟨⟨_, rfl, typed⟩, grown⟩
          exact ⟨.val typed, grown⟩)

/-- A call that returns a scalar result gives the same type as a
value, operand or result, with the same permissions in each case. -/
theorem ScalarEvaluation.call {prog ctx vars env f args t}
    (free : structFree prog f = true) (step : CallRunsAt prog ctx vars env f args (Returns t)) :
    ScalarRunsAt prog ctx vars env (.call f args) t :=
  fun {_} _ m calls frame => ScalarEvaluation.ofCall free fun n lt =>
    step n m (ctx.mono calls (Nat.le_of_lt lt)) frame

end MojoGrimoire.Soundness
