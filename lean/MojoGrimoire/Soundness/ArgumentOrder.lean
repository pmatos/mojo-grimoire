import MojoGrimoire.Soundness.StructArgs
import MojoGrimoire.Soundness.ScalarPrepare

/-!
Shared argument evaluation. A preparation rule states what each
pending argument denotes. Both scalar-root and field calls use the
same left-to-right traversal, keep pending arguments typed as the store
changes and account for temporary cells.
-/

namespace MojoGrimoire.Soundness

variable {building : Bool}
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- Per-position facts independent of the store, together with the
type at the current store and bounds for any new temporary. -/
def PreparedAt {prog : Program} (ctx : EvalContext prog) (env : Env)
    (fact : Expr → Param → Pending → Prop) (a : Expr) (prm : Param)
    (before : Array Value) (p : Pending) (store : Array Value) : Prop :=
  PendingAt prog env store prm p ctx.parts ∧ OverwritesAt ctx.fields env before store ∧
  fact a prm p ∧ (∀ l ∈ pendingTemps [p], before.size ≤ l ∧ l < store.size) ∧
  (∀ b r, p ≠ .arg (.tempBack b r))

/-- The non-borrowed arguments of the shared grammar never require
a temporary for an integer subscript. A list index reads a list. -/
theorem typedNoIndex {prog : Program} {parts policy vars env store a t}
    (typed : ScalarTypedIn policy prog True vars a t)
    (frame : ScalarFrameAt parts prog store vars env building) :
    ∀ q, a = .place q → intElemAt prog env q = false := by
  rintro q rfl
  cases q with
  | var | field | transferred => rfl
  | index p i =>
    cases typed with
    | field _ _ _ _ typed _ => simp [pathTy] at typed
    | elem found access list _ init _ =>
      obtain ⟨loc, _, lookup, -, -⟩ := frame.lookupList found access list (init trivial)
      simp [intElemAt, Interp.placeTy, lookup, varBinding, list]

/-- Every pending argument keeps its type in the last store. Its
position still identifies the source expression and parameter.
Each temporary occupies a distinct cell beyond the initial store. -/
theorem evalArgsWith {prog : Program} {ctx : EvalContext prog} {vars : List VarState} {env : Env}
    (fact : Expr → Param → Pending → Prop) :
    ∀ (params : List Param) (args : List Expr) (acc : List Pending) (fuel : Nat) (m : Machine),
      args.length = params.length →
      (∀ a prm, (a, prm) ∈ args.zip params → ∀ n (s : Machine), ctx.ready n →
        ScalarFrameAt ctx.parts prog s.store vars env building →
        RunsAs (do
          let p ← prepareArg prog (placeRef prog n env) (evalOperand prog n env)
            (evalResult prog n env ·) (fun a => match (generalizing := false) n with
              | 0 => fail .outOfFuel
              | k + 1 => evalResult prog k env a) prm a
          intElemArg prog env prm a p) s (fun p t => PreparedAt ctx env fact a prm s.store p t.store)) →
      ctx.ready fuel → ScalarFrameAt ctx.parts prog m.store vars env building →
      Executes (evalArgs prog fuel env params args acc) m (fun ps store => ∃ new,
        ps = acc.reverse ++ new ∧ new.length = params.length ∧
        (∀ prm p, (prm, p) ∈ params.zip new → PendingAt prog env store prm p ctx.parts) ∧
        (∀ a prm p, ((a, prm), p) ∈ (args.zip params).zip new → fact a prm p) ∧
        OverwritesAt ctx.fields env m.store store ∧
        (pendingTemps new).Nodup ∧ (∀ l ∈ pendingTemps new, m.store.size ≤ l ∧ l < store.size) ∧
        (∀ p ∈ new, ∀ b r, p ≠ .arg (.tempBack b r)))
  | _, _, _, 0, _, _, _, _, _ => Executes.out _ _
  | [], [], acc, n + 1, m, _, _, _, _ =>
    RunsAs.executes (argsDone ⟨[], by simp, rfl, by simp, by simp, OverwritesAt.refl _ _, .nil,
      by simp [pendingTemps], by simp⟩)
  | [], _ :: _, _, _ + 1, _, length, _, _, _
  | _ :: _, [], _, _ + 1, _, length, _, _, _ => by simp at length
  | prm :: tail, a :: rest, acc, n + 1, m, length, prepare, calls, frame => by
    have smaller := ctx.mono calls (Nat.le_succ n)
    have valid : ctx.fields = [] ∨ checkProgram prog = .ok () := .inr (ctx.accepted calls)
    refine RunsAs.executes (argsOrder (prepare a prm (.head _) n m smaller frame)
      fun p s ⟨pending, grown, here, temps, noBackHead⟩ => ?_)
    refine (evalArgsWith fact tail rest (p :: acc) n s (by simpa using length)
      (fun b q mem => prepare b q (.tail _ mem)) smaller (frame.overwrite grown valid)).runs.weaken ?_
    rintro ps store ⟨new, rfl, len, pendingRest, laterFacts, later, nodup, high, noBackTail⟩
    refine ⟨p :: new, by simp, by simp [len], fun q b mem => ?_, ?_, grown.trans later, ?_, ?_,
      fun q mem b r => ?_⟩
    · simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at mem
      rcases mem with ⟨rfl, rfl⟩ | mem
      · exact pending.overwrite later valid
      · exact pendingRest q b mem
    · intro b q x mem
      rcases List.mem_cons.mp mem with eq | mem
      · cases eq; exact here
      · exact laterFacts b q x mem
    · rw [pendingTemps_cons]
      refine List.nodup_append.mpr ⟨?_, nodup, fun l hl l' hl' eq => ?_⟩
      · rcases p with (_ | _ | _ | _) | _ | _ | _ | _ | _ <;> simp [pendingTemps]
      · have := (temps l hl).2
        have := (high l' hl').1
        omega
    · intro l mem
      rw [pendingTemps_cons, List.mem_append] at mem
      rcases mem with mem | mem
      · exact ⟨(temps l mem).1, Nat.lt_of_lt_of_le (temps l mem).2 later.size⟩
      · exact ⟨Nat.le_trans grown.size (high l mem).1, (high l mem).2⟩
    · rcases List.mem_cons.mp mem with rfl | mem
      · exact noBackHead b r
      · exact noBackTail q mem b r

/-- In a root call, the position facts recover the list of mutable
cells expected by the scalar and initializer call proofs. -/
theorem placeLocs_of_zip {env : Env} : ∀ {args : List Expr} {params : List Param} {ps : List Pending},
    args.length = params.length → ps.length = params.length →
    (∀ a prm p, ((a, prm), p) ∈ (args.zip params).zip ps →
      placeLocs [prm] [p] = (mutNames [a] [prm]).map (cellOf env)) →
    placeLocs params ps = (mutNames args params).map (cellOf env)
  | [], [], [], _, _, _ => rfl
  | a :: args, prm :: params, p :: ps, h, k, each => by
    have split : mutNames (a :: args) (prm :: params) = mutNames [a] [prm] ++ mutNames args params := by
      simp [mutNames]
    rw [placeLocs_cons, split, List.map_append, each a prm p (.head _)]
    exact congrArg _ (placeLocs_of_zip (args := args) (params := params) (ps := ps)
      (by simpa using h) (by simpa using k) fun b q x mem => each b q x (.tail _ mem))
  | [], _ :: _, _, h, _, _ | _ :: _, [], _, h, _, _ => by simp at h
  | _ :: _, _ :: _, [], _, h, _ | [], [], _ :: _, _, h, _ => by simp at h

/-- Evaluating the arguments of a call to a function whose parameters are
scalars or `read` struct parameters, without reading them, gives for each
parameter an argument of it, after the ones evaluated before, passes by
reference the cells of the variables passed `mut`, in order, puts each
construction into a temporary past every cell of the store it starts
from, each in a cell of its own, and overwrites only scalars in cells of
the variables. -/
theorem evalArgs_typed {prog : Program} {vars : List VarState} {env : Env} :
    ∀ (params : List Param) (args : List Expr) (acc : List Pending) (fuel : Nat) (m : Machine),
      (∀ prm ∈ params, scalarParam prm = true ∨ structParam prog prm = true) →
      args.length = params.length →
      (∀ a prm, (a, prm) ∈ args.zip params → ¬ Forwarded prog vars a prm → ScalarTyped prog vars a prm.ty) →
      (∀ a prm, (a, prm) ∈ args.zip params → prm.conv = .mutable → ∃ x, a = .place (.var x)) →
      (∀ a prm, (a, prm) ∈ args.zip params → ¬ Forwarded prog vars a prm → TypedRuns prog vars env a prm.ty) →
      SafeCalls prog fuel → ScalarFrame prog m.store vars env building →
      Executes (evalArgs prog fuel env params args acc) m (fun ps store => ∃ new,
        ps = acc.reverse ++ new ∧ new.length = params.length ∧
        (∀ prm p, (prm, p) ∈ params.zip new → PendingAt prog env store prm p) ∧
        placeLocs params new = (mutNames args params).map (cellOf env) ∧ Overwrites env m.store store ∧
        (pendingTemps new).Nodup ∧ (∀ l ∈ pendingTemps new, m.store.size ≤ l ∧ l < store.size) ∧
        (∀ p ∈ new, ∀ b r, p ≠ .arg (.tempBack b r)))
  | params, args, acc, fuel, m, each, length, typed, places, runs, calls, frame => by
    refine (evalArgsWith (ctx := .scalar prog)
      (fun a prm p => placeLocs [prm] [p] = (mutNames [a] [prm]).map (cellOf env))
      params args acc fuel m length ?_ calls frame).weaken ?_
    · intro a prm mem n m calls frame
      have noIndex : ∀ q, a = .place q → intElemAt prog env q = false := by
        by_cases borrowed : Forwarded prog vars a prm
        · obtain ⟨-, p, x, _, rfl, root, -⟩ := borrowed
          rintro q eq
          cases eq
          cases p <;> first | rfl | simp [placeRoot] at root
        exact typedNoIndex (typed a prm mem borrowed) frame
      apply RunsAs.bind (q := fun p s => PreparedAt (.scalar prog) env
        (fun b q x => placeLocs [q] [x] = (mutNames [b] [q]).map (cellOf env)) a prm m.store p s.store)
      · by_cases borrowed : Forwarded prog vars a prm
        · exact (prepareArg_forward borrowed n m frame).runs
        rcases each prm (List.of_mem_zip mem).2 with param | param
        · have value : ValueTy prm.ty := by rcases (scalarParam_parts param).2 with h | h <;> simp [ValueTy, h]
          have arg := typed a prm mem borrowed
          exact (prepareArg_scalar param arg (places a prm mem)
            ((runs a prm mem borrowed).1 value) n m calls frame).runs.weaken
              fun p _ ⟨pending, grown, locs, noBack⟩ =>
                ⟨pending, grown, locs, by simp [pendingTemps_scalar param pending noBack], noBack⟩
        · obtain ⟨S, hS⟩ := structParam_ty param
          refine (prepareArg_struct (ctx := .scalar prog) param (typed a prm mem borrowed)
            ((runs a prm mem borrowed).2 S hS) n m calls frame).runs.weaken ?_
          rintro p _ ⟨pending, grown, _, high, noBack⟩
          have read := (passedByValue_struct param).2
          exact ⟨pending, grown, by rcases p with (_ | _ | _ | _) | _ | _ | _ | _ | _ <;>
            simp [placeLocs, mutNames, read], high, noBack⟩
      · intro p _ h
        rw [intElemArg_eq_pure prog env prm a p noIndex]
        exact RunsAs.pure h
    · rintro ps store ⟨new, eq, len, pending, facts, rest⟩
      exact ⟨new, eq, len, pending, placeLocs_of_zip length len facts, rest⟩

end MojoGrimoire.Soundness
