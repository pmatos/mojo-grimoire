import MojoGrimoire.Soundness.RunMain
import MojoGrimoire.Soundness.ScalarOrder
import MojoGrimoire.Soundness.ScalarBind
import MojoGrimoire.Soundness.StructCall
import MojoGrimoire.Soundness.StructArgs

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

/-- The variables of `env` that the arguments `args` pass to the `mut`
parameters among `params`. -/
def mutBindings (env : Env) (args : List Expr) (params : List Param) : Env :=
  env.filter fun b => (mutNames args params).contains b.1

/-- Every variable a call passes `mut` is bound in the caller's frame, in
the cell of the variable it reaches: itself, or the variable a reference
into a whole variable points into. That variable is bound at the root
of its cell, and its access is not `read`. -/
theorem mutNames_root {prog : Program} {vars : List VarState} {env : Env} {store : Array Value}
    {fd : FunDecl} {args : List Expr} (argsRun : ArgsRun prog vars env fd args)
    (frame : ScalarFrame prog store vars env building) {x : Name} (mem : x ∈ mutNames args fd.params) :
    ∃ w loc b, vars.find? (·.name == varRoot vars x) = some w ∧ w.name = varRoot vars x ∧
      env.lookup (varRoot vars x) = some (varBinding loc w) ∧ env.lookup x = some b ∧
      b.ref.loc = loc ∧ w.access ≠ .readOnly := by
  obtain ⟨prm, hp⟩ := mem_mutNames mem
  generalize hty : prm.ty = t
  have typed := argsRun.typed _ _ hp (by
    rintro ⟨-, p, y, v, eq, root, found, read, -⟩
    cases eq
    obtain rfl := Option.some.inj root
    exact canChange_readOnly (argsRun.changeable _ mem _ found) read)
  rw [hty] at typed
  cases typed with
  | var found access scalar =>
    have name : _ = x := eq_of_beq (List.find?_some (p := fun v : VarState => v.name == x) found)
    have root : varRoot vars x = x := ScalarCheck.PlainVar.root fun u seen => by
      rw [found] at seen
      cases seen
      exact access.notAlias
    obtain ⟨loc, w, lookup, -⟩ := frame.lookup (List.mem_of_find?_eq_some found) access scalar
    rw [root]
    exact ⟨_, loc, _, found, name, name ▸ lookup, name ▸ lookup, rfl,
      canChange_readOnly (argsRun.changeable x mem _ found)⟩
  | @refVar _ _ y m sub found access scalar _ =>
    obtain ⟨b, w, bound, origin, root, plain, ty⟩ := frame.refRoot found access
    have nameW : w.name = y := eq_of_beq (List.find?_some (p := fun u : VarState => u.name == y) root)
    obtain ⟨loc, -, held, -⟩ := frame.lookup (List.mem_of_find?_eq_some root) plain (ty ▸ scalar)
    rw [nameW] at held
    have changes := argsRun.changeable x mem _ found
    rw [access, Access.canChange] at changes
    subst changes
    rw [varRoot_alias found access rfl]
    exact ⟨w, loc, b, root, nameW, held, bound, by rw [origin.var_ref held]; rfl,
      canChange_readOnly (frame.positional.rootMutable frame.distinct found access root)⟩
  | field _ _ _ notVar => exact absurd rfl (notVar x)

/-- Every variable a call passes `mut` is bound in the caller's frame. -/
theorem mutNames_bound {prog : Program} {vars : List VarState} {env : Env} {store : Array Value}
    {fd : FunDecl} {args : List Expr} (argsRun : ArgsRun prog vars env fd args)
    (frame : ScalarFrame prog store vars env building) {x : Name} (mem : x ∈ mutNames args fd.params) :
    ∃ b, env.lookup x = some b := by
  obtain ⟨-, -, b, -, -, -, lookup, -⟩ := mutNames_root argsRun frame mem
  exact ⟨b, lookup⟩

/-- The cells that a call passes by reference to `mut` parameters are
pairwise distinct: the variables it passes reach distinct variables,
which may change, and a variable of a frame that may change shares its
cell with no other variable that is no reference. -/
theorem argLocs_nodup {prog : Program} {vars : List VarState} {env : Env} {store : Array Value}
    {fd : FunDecl} {args : List Expr} (argsRun : ArgsRun prog vars env fd args)
    (frame : ScalarFrame prog store vars env building) :
    ((mutNames args fd.params).map (cellOf env)).Nodup := by
  have same : (mutNames args fd.params).map (cellOf env) =
      ((mutNames args fd.params).map (varRoot vars)).map (cellOf env) := by
    rw [List.map_map]
    refine List.map_congr_left fun x hx => ?_
    obtain ⟨w, loc, b, -, -, held, bound, at_, -⟩ := mutNames_root argsRun frame hx
    simp [cellOf, held, bound, at_, varBinding]
  rw [same]
  refine nodup_map_on (fun r hr r' hr' eq => ?_) argsRun.exclusive
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
  obtain ⟨x', hx', rfl⟩ := List.mem_map.mp hr'
  obtain ⟨w, loc, -, fw, nw, held, -, -, writable⟩ := mutNames_root argsRun frame hx
  obtain ⟨w', loc', -, fw', nw', held', -, -, -⟩ := mutNames_root argsRun frame hx'
  simp only [cellOf, held, held', Option.map_some, Option.getD_some] at eq
  by_cases ne : varRoot vars x = varRoot vars x'
  · exact ne
  · exact absurd eq (frame.apart_root (List.mem_of_find?_eq_some fw) (List.mem_of_find?_eq_some fw')
      (by rw [nw, nw']; exact ne) writable (nw ▸ held) (nw' ▸ held') rfl rfl rfl)

/-- The variables a call passes `mut` are variables of the caller. -/
theorem mutBindings_sub (env : Env) (args : List Expr) (params : List Param) :
    ∀ b ∈ mutBindings env args params, b ∈ env :=
  fun _ mem => (List.mem_filter.mp mem).1

/-- A cell of `base` that holds a scalar in a store that overwrites `base`
held a scalar of the same type in `base`. -/
theorem Overwrites.back {env : Env} {base new : Array Value} (h : Overwrites env base new) {i : Nat}
    (lt : i < base.size) {t : Ty} {w : Value} (slot : new[i]? = some w) (typed : ScalarValue t w) :
    ∃ w0, base[i]? = some w0 ∧ ScalarValue t w0 := by
  rcases h.cells i lt with same | ⟨-, u, w0, w', old, now, h0, h'⟩
  · exact ⟨w, same ▸ slot, typed⟩
  · rw [slot] at now
    cases now
    exact ⟨w0, old, ScalarValue.unique h' typed ▸ h0⟩

/-- Calling a function on its evaluated and read arguments, when every
function is safe to call with less fuel, changes, of the cells of the
store `base` the caller had before its arguments, only those it passes
mutable, which are cells of the variables `passed`: each goes from a
scalar of its parameter's type to another, and every other cell keeps its
contents. The temporaries it passes lie past `base`, and the function
leaves each whole. The store only grows, and the call gives back a value
of the function's result type, provided `fin` keeps the cells of `base`. -/
theorem callFun_mut {prog : Program} {fd : FunDecl} {env passed : Env} {as : List Arg}
    {fin : Result → List Arg → EvalM Unit} (base : Array Value) (s : Machine) (j : Nat) (mem : fd ∈ prog.funs)
    (calls : SafeCalls prog (j + 1)) (lenAs : as.length = fd.params.length)
    (typedAs : ∀ prm a, (prm, a) ∈ fd.params.zip as → ArgAt prog env s.store prm a)
    (distinct : (argLocs fd.params as).Nodup) (tempDistinct : (tempLocs as).Nodup)
    (named : ∀ loc ∈ argLocs fd.params as, ∃ c ∈ passed, c.2.ref.loc = loc)
    (grown : Overwrites passed base s.store) (below : ∀ l ∈ argLocs fd.params as, l < base.size)
    (above : ∀ l ∈ tempLocs as, base.size ≤ l)
    (allocated : ∀ b ∈ env, b.2.ref.loc < base.size)
    (noOut : ∀ prm ∈ fd.params, prm.conv ≠ .out)
    (noList : ∀ prm ∈ fd.params, ∀ u, prm.ty ≠ .list u)
    (finish : ∀ r (t : Machine), Returns fd.result r → Overwrites passed base t.store →
      (∀ l ∈ tempLocs as, ∃ w ty, t.store[l]? = some w ∧ WholeValue prog ty w) →
      Executes (fin r as) t (fun _ store => Overwrites passed base store)) :
    Executes (callFun prog j fd as fin) s
      (fun r store => Returns fd.result r ∧ Overwrites passed base store) := by
  have apartTemps : ∀ l ∈ tempLocs as, l ∉ argLocs fd.params as := fun l hl ha =>
    absurd (above l hl) (Nat.not_le.mpr (below l ha))
  apply callFun_of_body (narrow := fun r s post => ⟨post.1.narrow, post.2⟩)
    (bound := fun env' store => ParamCells prog fd.params store env' ∧
      Overwrites [] s.store store ∧
      (∀ q b, (q, b) ∈ fd.params.zip env' → BoundCell env s.store fd.params as q b) ∧
      ∀ l ∈ tempLocs as, ∃ b ∈ env', b.2.ref = ⟨l, []⟩ ∧ b.2.owned = false)
    (returned := fun r store => Returns fd.result r ∧ Overwrites passed base store ∧
      ∀ l ∈ tempLocs as, ∃ w ty, store[l]? = some w ∧ WholeValue prog ty w) j (by
      rw [List.find?_eq_none]; intro p mem; simp [noOut p mem])
  · exact bindParams_scalar (j - 1) s noOut lenAs typedAs distinct tempDistinct apartTemps
      fun l hl b hb => Nat.ne_of_lt (Nat.lt_of_lt_of_le (allocated b hb) (above l hl))
  · rintro n env' t eq ⟨cells, bound, past, temps⟩
    exact (calls.ordinary fd mem n (by omega) t env' cells).weaken fun _ _ ⟨r, confined, borrowed⟩ =>
      ⟨r, confined.overwrites_bound borrowed (grown.trans (bound.mono (by simp))) (fun b mem => by
        obtain ⟨q, hq⟩ := exists_zip_of_mem cells.length mem
        rcases past q b hq with high | ⟨inArgs, rest⟩ | ⟨inTemps, -⟩ | ⟨-, ⟨s0, fs, held⟩ | ⟨_, _, ty, -⟩, d, hd, same⟩
        · exact .inl (Nat.le_trans grown.size high)
        · obtain ⟨owned, root, w, slot, typed⟩ := rest
          obtain ⟨w0, slot0, typed0⟩ := grown.back (below _ inArgs) slot typed
          exact .inr (.inl ⟨owned, root, named _ inArgs, w0, slot0, typed0⟩)
        · exact .inl (above _ inTemps)
        · have lt : b.2.ref.loc < base.size := same ▸ allocated d hd
          rcases grown.cells _ lt with kept | ⟨-, _, _, _, -, now, -, hv⟩
          · exact .inr (.inr ⟨s0, fs, kept.symm.trans held⟩)
          · rw [held] at now
            exact (hv.ne_struct (Option.some.inj now).symm).elim
        · exact absurd ty (noList q (List.of_mem_zip hq).1 _)) cells.plain, fun l hl => by
        obtain ⟨b, hb, at_, owned⟩ := temps l hl
        obtain ⟨w, slot, whole⟩ := borrowed b hb (cells.plain b hb) owned
        rw [at_, partAt_root] at slot
        obtain ⟨q, hq⟩ := exists_zip_of_mem cells.length hb
        obtain ⟨-, _, _, eq, -⟩ := cells.cells q b hq
        exact ⟨w, b.2.ty, slot, whole.whole (by rw [eq]; exact noList q (List.of_mem_zip hq).1)⟩⟩
  · rintro n r t - ⟨typed, e3, temps⟩
    exact (finish r t typed e3 temps).weaken fun _ store h => ⟨typed, h⟩

/-- A store that overwrites `base` keeps doing so once cells past `base`
change, as long as it keeps its size. -/
theorem Overwrites.past {env : Env} {base old new : Array Value} (h : Overwrites env base old)
    (size : new.size = old.size) (cells : List Nat) (high : ∀ l ∈ cells, base.size ≤ l)
    (kept : ∀ i, i ∉ cells → new[i]? = old[i]?) : Overwrites env base new := by
  refine ⟨size ▸ h.size, fun i lt => ?_⟩
  have out : i ∉ cells := fun mem => absurd (high i mem) (Nat.not_le.mpr lt)
  rw [kept i out]
  exact h.cells i lt

/-- A call to a function with scalar parameters, or `read` struct ones,
of arguments of their types, when every function is safe to call with less fuel, first
evaluates its arguments, which overwrite the store for the caller's
variables as any expression does. The call itself then changes only the
cells of the variables it passes `mut` (`callFun_mut`). It gives back a
value of the function's result type, or nothing when it is discarded,
once it destroys that value. -/
theorem evalCall_returns {prog : Program} {vars f fd env m fuel} {args : List Expr} (discard : Bool)
    (callee : ScalarCallee prog f fd) (argsRun : ArgsRun prog vars env fd args)
    (calls : SafeCalls prog fuel) (frame : ScalarFrame prog m.store vars env building) :
    Executes (evalCall prog fuel env (.call f args) [] [] [] discard) m (fun r store =>
      (discard = true → r = .value .none) ∧ (discard = false → Returns fd.result r) ∧
        Overwrites env m.store store) := by
  cases fuel with
  | zero => exact Executes.out _ _
  | succ j =>
    refine RunsAs.executes (callOrder (Q := fun r s => Returns fd.result r ∧ Overwrites env m.store s.store)
      (findStruct_free callee.free) callee.found callee.noOut callee.origin
      (evalArgs_typed fd.params args [] j m callee.params argsRun.arity
        argsRun.typed argsRun.places argsRun.runs (calls.mono (Nat.le_succ j))
        frame).runs
      ?_ ?_ ?_)
    · rintro qs s ⟨ps, hq, len, pending, -, -⟩ p mem
      simp only [List.reverse_nil, List.nil_append] at hq
      subst qs
      obtain ⟨prm, hp⟩ := exists_zip_of_mem len mem
      exact (pending prm p hp).loadsTyped (callee.params prm (List.of_mem_zip hp).1)
    · rintro qs s ⟨ps, hq, len, pending, locs, e0, tempNodup, tempHigh, noBack⟩
      simp only [List.reverse_nil, List.nil_append] at hq
      subst qs
      have lenAs : (ps.map (pendingValue s.store)).length = fd.params.length := by simp [len]
      have distinct : (argLocs fd.params (ps.map (pendingValue s.store))).Nodup := by
        rw [argLocs_map, locs]
        exact argLocs_nodup argsRun frame
      have named (loc : Nat) (inArgs : loc ∈ argLocs fd.params (ps.map (pendingValue s.store))) :
          ∃ c ∈ mutBindings env args fd.params, c.2.ref.loc = loc := by
        rw [argLocs_map, locs] at inArgs
        obtain ⟨x, hx, eq⟩ := List.mem_map.mp inArgs
        obtain ⟨c, lookup⟩ := mutNames_bound argsRun frame hx
        refine ⟨(x, c), List.mem_filter.mpr ⟨lookup_mem lookup, by simpa using hx⟩, ?_⟩
        rw [← eq]
        simp [cellOf, lookup]
      have below (l : Nat) (inArgs : l ∈ argLocs fd.params (ps.map (pendingValue s.store))) : l < m.store.size := by
        rw [argLocs_map, locs] at inArgs
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp inArgs
        obtain ⟨c, lookup⟩ := mutNames_bound argsRun frame hx
        simpa [cellOf, lookup] using frame.allocated _ (lookup_mem lookup)
      have noBackArgs : ∀ a ∈ ps.map (pendingValue s.store), ∀ b r, a ≠ .tempBack b r := by
        intro arg ha
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
        match q with
        | .arg a => exact fun b r h => noBack (.arg a) hq b r (congrArg Pending.arg h)
        | .load o | .copy o | .temp o | .literal o n | .move p => exact fun b r h => by cases h
      rw [← tempLocs_map s.store] at tempNodup tempHigh
      refine (callFun_mut m.store s j callee.mem calls lenAs (pendingValues_args (fun prm mem => (callee.params prm mem).imp_right structParam_ty) pending)
        distinct tempNodup (fun l mem => (named l mem).imp fun c h =>
          ⟨mutBindings_sub env args fd.params c h.1, h.2⟩) e0 below (fun l mem => (tempHigh l mem).1)
        frame.allocated callee.noOut (fun p hp => notListParam (callee.params p hp))
        fun r t typed e3 temps => ?_).runs.weaken ?_
      · have each : ∀ p ∈ ps, NoPendingTemp p := fun p mem o n => by
          obtain ⟨prm, hp⟩ := exists_zip_of_mem len mem
          have := pending prm p hp
          constructor <;> rintro rfl <;> exact this
        refine (callEnd_temps frame.noDeinit each (fun i q hi => ?_) tempNodup noBackArgs
          fun eq => ?_).weaken fun _ store ⟨size, kept⟩ =>
            e3.past size _ (fun l mem => (tempHigh l mem).1) kept
        · obtain ⟨prm, hp⟩ := exists_zip_of_mem len (List.mem_of_getElem? hi)
          obtain ⟨-, root, -, -⟩ := pending prm _ hp
          refine ⟨root, temps q.loc (temp_mem_tempLocs (k := i) ?_)⟩
          simp [hi, pendingValue]
        · subst eq
          exact destroy_returned typed prog j t
      · rintro r s' ⟨typed, e3⟩
        exact ⟨typed, e3⟩
    · rintro r s ⟨⟨v, rfl, hv⟩, grown⟩
      cases discard
      · exact ⟨nofun, fun _ => ⟨v, rfl, hv⟩, grown⟩
      · exact ⟨fun _ => rfl, nofun, grown⟩

/-- A call gives back a value of its function's result type and
overwrites only scalars in cells of the caller's variables. -/
theorem evalResult_call {prog : Program} {vars f fd env m fuel} {args : List Expr}
    (callee : ScalarCallee prog f fd) (argsRun : ArgsRun prog vars env fd args)
    (calls : SafeCalls prog fuel) (frame : ScalarFrame prog m.store vars env building) :
    Executes (evalResult prog fuel env (.call f args)) m
      (fun r store => Returns fd.result r ∧ Overwrites env m.store store) := by
  cases fuel with
  | zero => exact Executes.out _ _
  | succ n =>
    rw [evalResult]
    exact ((evalCall_returns false callee argsRun (calls.mono (Nat.le_succ n)) frame).weaken
      fun _ _ ⟨_, typed, grown⟩ => ⟨typed rfl, grown⟩).nested 1

/-- The value, operand and result of a call, from what it gives at each
fuel: a value of the type `t`, in a store that overwrites only scalars in
cells of the caller's variables. -/
theorem ScalarEvaluation.ofCall {prog : Program} {f env m fuel t} {args : List Expr}
    (free : structFree prog f = true)
    (result : ∀ k ≤ fuel, Executes (evalResult prog k env (.call f args)) m
      (fun r store => Returns t r ∧ Overwrites env m.store store)) :
    ScalarEvaluation prog fuel env m (.call f args) t := by
  refine ⟨?_, ?_, result fuel (Nat.le_refl _)⟩
  · cases fuel with
    | zero => exact Executes.out _ _
    | succ n =>
      change Executes (nested 1 (do (← evalResult prog n env (.call f args)).read)) m _
      apply Executes.nested 1
      apply (result n (Nat.le_succ n)).bind
      rintro _ s ⟨⟨v, rfl, typed⟩, grown⟩
      exact Executes.pure ⟨typed, grown⟩
  · cases fuel with
    | zero => exact Executes.out _ _
    | succ n =>
      rw [operandNow n (fun _ h => Expr.noConfusion h) (fun _ _ h => Expr.noConfusion h)
        (fun _ h => Expr.noConfusion h) (fun _ _ _ _ _ h => Expr.noConfusion h)
        (fun _ _ h => Expr.noConfusion h) (lateCall_free free _)]
      apply Executes.nested 1
      apply (result n (Nat.le_succ n)).bind
      rintro _ s ⟨⟨v, rfl, typed⟩, grown⟩
      exact Executes.pure ⟨.val typed, grown⟩

/-- The value, operand and result of a call: a value of its function's
result type, in a store that overwrites only scalars in cells of the
caller's variables. -/
theorem ScalarEvaluation.call {prog : Program} {vars f fd env m fuel} {args : List Expr}
    (callee : ScalarCallee prog f fd) (argsRun : ArgsRun prog vars env fd args)
    (calls : SafeCalls prog fuel) (frame : ScalarFrame prog m.store vars env building) :
    ScalarEvaluation prog fuel env m (.call f args) fd.result :=
  ScalarEvaluation.ofCall callee.free fun _ le =>
    evalResult_call callee argsRun (calls.mono le) frame

end MojoGrimoire.Soundness
