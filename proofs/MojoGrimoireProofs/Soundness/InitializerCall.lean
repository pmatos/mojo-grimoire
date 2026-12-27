import MojoGrimoireProofs.Soundness.ReceiverPath
import MojoGrimoireProofs.Soundness.ScalarCallValue

/-!
Construction by an explicit initializer. The receiver is allocated before
evaluating the arguments. It is separate from the caller's cells, the
argument temporaries and the fresh cells bound to parameters. The body
must complete the receiver before the first read, inside the function.
The call then destroys argument temporaries, leaving that receiver for
the second read, which gives the construction its value.

The caller can itself be constructing a receiver. For the initializer
blocks covered by `safeInitializerWrites`, the body obligation includes
the replacement that `initReturns` inserts for a return of a copy or
a recursive construction.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- A block has no return with a value, including in its branches and loops. -/
def noValueReturn : List Stmt → Bool
  | [] => true
  | .ret (some _) :: _ => false
  | .ifElse _ a b :: rest => noValueReturn a && noValueReturn b && noValueReturn rest
  | .whileLoop _ body :: rest => noValueReturn body && noValueReturn rest
  | _ :: rest => noValueReturn rest

/-- Without a value return, tracking aliases of the receiver changes no statement. -/
theorem initBody_of_noValueReturn (aliases : List Name) (body : List Stmt)
    (plain : noValueReturn body = true) : initBody aliases body = body := by
  induction aliases, body using initBody.induct <;>
    simp_all [noValueReturn, initBody]

/-- Initializers with only bare returns run their original bodies. -/
theorem initReturns_of_noValueReturn (fd : FunDecl) (plain : noValueReturn fd.body = true) :
    initReturns fd = fd := by
  simp [initReturns, initBody_of_noValueReturn [] fd.body plain]

/-- Including the receiver as the first argument shifts all temporary
indices by one. The receiver is a place, so it adds no temporary. -/
theorem madeBy_receiver (r : Ref) (ps : List Pending) :
    madeBy 0 ⟨[], []⟩ (.arg (.place r) :: ps) = madeBy 1 ⟨[], []⟩ ps := by
  have turns : ∀ js : List Nat, inTurn [] js = js := fun _ => rfl
  simp [madeBy, turns, List.range_succ_eq_map, List.flatMap_map]

/-- The arguments of an initializer have no setter's order. -/
theorem setterCallee_empty : setterCallee "" = false := by
  simp [setterCallee, pairedCallee_of_none getterFor unnamed_method]

/-- A read of the completed receiver at the root of its cell succeeds
without changing the store. -/
theorem readReceiver {prog : Program} {s : Name} {m : Machine} {loc : Nat} {v : Value}
    (slot : m.store[loc]? = some v) (whole : WholeValue prog (.struct s) v) :
    ReadOnly (readRef ⟨loc, []⟩) m v :=
  (inspectPart (r := ⟨loc, []⟩) slot (w := v) rfl).readRef whole.initialized _

/-- Calling the initializer with the fresh receiver followed by the loaded
arguments. The first read is part of the call itself. The finalizer sees
the same receiver and every temporary that held a struct. -/
theorem callInitializer {prog : Program} {sd : StructDecl} {fd : FunDecl} {params : List Param}
    {env : Env} {base : Array Value} {m : Machine} {args : List Arg} {blank : Value}
    {fin : Result → List Arg → EvalM Unit} {raised : List Arg → EvalM Unit} {fuel : Nat}
    (ok : checkProgram prog = .ok ()) (structs : PlainStructs prog) (isInit : fd.name = "__init__")
    (signature : fd.params = ⟨.out, "self", .struct sd.name⟩ :: params)
    (safe : SafeInitializerBody prog sd fd fuel)
    (entry : m.store[base.size]? = some blank)
    (shape : InitializerValue prog (.struct sd.name) blank)
    (empty : blank.empty = !sd.fields.isEmpty)
    (grown : Overwrites env base m.store)
    {given : List Arg} (reads : ReadOnly (registerArgs prog {initReturns fd with params} args) m given)
    (bind : Executes (bindParams prog (fuel - 1) params given) m (fun rest store =>
      ParamCells prog params store rest ∧ Overwrites [] m.store store ∧
      ∀ b ∈ rest, b.2.ref.loc ≠ base.size ∧ (base.size ≤ b.2.ref.loc ∨
        (b.2.owned = false ∧ b.2.ref.path = [] ∧ (∃ c ∈ named env, c.2.ref.loc = b.2.ref.loc) ∧
          ∃ w, base[b.2.ref.loc]? = some w ∧ ScalarValue b.2.ty w) ∨ StructRoot base b.2.ref)))
    (finish : ∀ (t : Machine) v, WholeValue prog (.struct sd.name) v → Overwrites env base t.store →
      (∀ i, base.size < i → ∀ s fs, m.store[i]? = some (.struct s fs) → t.store[i]? = m.store[i]?) →
      Executes (fin (.value v) (.place ⟨base.size, []⟩ :: args)) t (fun _ store =>
        Overwrites env base store ∧ store[base.size]? = t.store[base.size]?)) :
    Executes (callFun prog fuel (initReturns fd) (.place ⟨base.size, []⟩ :: args) fin raised) m
      (fun _ store => Overwrites env base store ∧
        ∃ v, store[base.size]? = some v ∧ WholeValue prog (.struct sd.name) v) := by
  cases fuel with
  | zero => exact Executes.out _ _
  | succ n =>
    rw [callFun]
    apply Executes.nested 1
    rw [ite_eq_right (by
      rw [Check.givesCopy_none (by rw [show (initReturns fd).name = "__init__" from isInit]; decide +kernel)]
      simp only [initReturns, isInit]; decide +kernel)]
    have head : (initReturns fd).params = ⟨.out, "self", .struct sd.name⟩ :: params := signature
    unfold releasingBacks
    apply Executes.releasing
    rw [registerReceiver head, head, bind_assoc]
    apply reads.bindExec
    rw [pure_bind]
    have own : bodyProgram prog (initReturns fd) = prog := by
      rw [bodyProgram, show (initReturns fd).name = "__init__" from isInit]
      rfl
    rw [own]
    apply (bindOutReceiver (s := sd.name) (r := ⟨base.size, []⟩) bind).bind
    rintro _ u ⟨rest, rfl, cells, bound, locations⟩
    have away := fun b hb => (locations b hb).1
    have lt := (getElem?_eq_some_iff.mp entry).choose
    have slot := (bound.outside lt (by simp)).trans entry
    apply (safe n (Nat.lt_succ_self n) u rest base.size blank (by simpa [signature] using cells)
      away slot (.blank shape) empty).leaving.releasing.bind
    rintro r t ⟨v, ready, body, borrowed⟩
    have whole := ready.whole ok structs
    have below := Nat.lt_of_lt_of_le lt bound.size
    have filled : t.store[base.size]? = some v := by
      rw [body.outside _ (by simpa using below) fun b hb => away b (mem_of_named hb)]
      simp [below]
    have first : ReadOnly (outResult prog (initReturns fd)
        (("self", ⟨⟨base.size, []⟩, false, .struct sd.name, false, some .out⟩) :: rest) r) t (.value v) := by
      simp only [outResult, head, List.find?_cons, beq_self_eq_true, List.lookup, ite_true, lift_bind, lift_pure]
      exact (readReceiver filled whole).bind (ReadOnly.pure _ _)
    apply first.bindExec
    have before := (grown.trans (bound.mono (by simp))).past
      (by simp : (u.store.setIfInBounds base.size v).size = u.store.size)
      [base.size] (by simp) (fun i ne => Array.getElem?_setIfInBounds_ne (Ne.symm (by simpa using ne)))
    have changes := body.overwrites_bound borrowed before (fun b hb => (locations b (mem_of_named hb)).2)
      (fun b hb => cells.plain b (mem_of_named hb)) (by simp)
    refine (finish t v whole changes ?_).bind fun _ _ result =>
      Executes.pure ⟨result.1, v, result.2.trans filled, whole⟩
    intro i high s fs held
    have same := bound.outside (getElem?_eq_some_iff.mp held).choose (by simp)
    have other : (u.store.setIfInBounds base.size v)[i]? = m.store[i]? :=
      (Array.getElem?_setIfInBounds_ne (Nat.ne_of_lt high)).trans same
    exact ((body.structs (other.trans held)).unchanged (by simp)).trans other

/-- A construction whose initializer satisfies the body contract gives a
whole struct and can overwrite only the caller's scalar variables. -/
theorem evalInitializer {prog : Program} {sd : StructDecl} {fd : FunDecl} {params : List Param}
    {vars : List VarState} {env : Env} {m : Machine} {args : List Expr} {n : Nat}
    (ok : checkProgram prog = .ok ()) (structs : PlainStructs prog) (ordinary : Check.OrdinaryCallee sd.name)
    (found : Check.Declares prog sd.name sd) (init : sd.init = some fd)
    (isInit : fd.name = "__init__") (signature : fd.params = ⟨.out, "self", .struct sd.name⟩ :: params)
    (each : ∀ prm ∈ params, scalarParam prm = true ∨ structParam prog prm = true)
    (argsRun : ArgsRun prog vars env {fd with params} args)
    (calls : SafeCalls prog n) (safe : SafeInitializerBody prog sd fd n)
    {building : Bool} (frame : ScalarFrame prog m.store vars env building) :
    Executes (evalCall prog (n + 1) env (.call sd.name args) [] [] [] false) m
      (fun r store => (∃ v, r = .value v ∧ WholeValue prog (.struct sd.name) v) ∧
        Overwrites env m.store store) := by
  have turns : calleeTurns sd.name = ([], sd.name) := by simp [calleeTurns, ordinary.turns]
  have hidden : callTemps (.call sd.name args) [] = ⟨[], []⟩ := rfl
  have lateNone (backs : Bool) : lateDrops backs [] = ([], []) := by cases backs <;> rfl
  rw [evalCall]
  simp only [hidden, List.filter_nil, lateNone, callEnds, turns, ordinary.struct, found.found, constructWith, init,
    Bool.false_and, signature, List.tail_cons, callTurned, turnsAfter, List.isEmpty_nil, ite_true, Bool.false_eq_true, ite_false,
    bind_assoc, pure_bind]
  apply Executes.nested 1
  rw [← bind_assoc]
  apply (allocateInitializer_of_check structs found).bind
  rintro _ a ⟨rfl, existing, blank, entry, shape, empty⟩
  have allocated := existing.overwrites env
  apply (evalArgs_typed setterCallee_empty (by decide +kernel) params args [] n a each argsRun.arity argsRun.typed argsRun.places
    argsRun.runs calls (frame.overwrite allocated)).bind
  rintro ps s ⟨_, rfl, len, pending, locs, grown, distinct, temps⟩
  have loads : ∀ p ∈ ps, PendingLoads s.store p := by
    intro p mem
    obtain ⟨prm, hp⟩ := exists_zip_of_mem len mem
    exact (pending prm p hp).loadsTyped (each prm (List.of_mem_zip hp).1)
  apply (loadArgs_loads loads prog n env).bindExec
  apply (dropEmptyRead prog n env s).bindExec
  have here : m.store.size < a.store.size := (getElem?_eq_some_iff.mp entry).choose
  have current := (grown.outside here (fun b hb => Nat.ne_of_lt (frame.allocated b hb))).trans entry
  have noOut : ∀ prm ∈ params, prm.conv ≠ .out := by
    intro prm mem
    have valid : ArgParam prog prm := (each prm mem).elim ArgParam.scalar ArgParam.struct
    rcases valid.1 with h | h | h <;> simp [h]
  have typed := pendingValues_args (fun q mem => (each q mem).imp_right structParam_ty) pending
  obtain ⟨given, done, reads⟩ := registerArgs_gives (fd := {initReturns fd with params}) noOut typed
  refine (callInitializer ok structs isInit signature safe current shape empty (allocated.trans grown) reads ?_ ?_).bind ?_
  · have high (i) (hi : i ∈ tempLocs (ps.map (pendingValue s.store))) : m.store.size < i :=
      Nat.lt_of_lt_of_le here (temps i (by rwa [tempLocs_map] at hi)).1
    refine (bindParams_scalar (n - 1) s noOut (by simp [done.length, len]) done.typed
      (PlacesApart.ofRoots done.typed (by rw [done.places, argLocs_map, locs]; exact argLocs_nodup argsRun frame))
      (by rwa [done.temps, tempLocs_map])
      (fun i hi b hb => Nat.ne_of_lt (Nat.lt_trans (frame.allocated b hb) (high i (done.temps ▸ hi))))).weaken ?_
    rintro rest store ⟨cells, bound, past, -⟩
    have entered : Overwrites env m.store s.store := allocated.trans grown
    refine ⟨cells, bound, fun b hb => ?_⟩
    obtain ⟨prm, hp⟩ := exists_zip_of_mem cells.length hb
    rcases (past prm b hp).roots done.typed with fresh | ⟨_, ⟨c, hc, eq⟩, owned, root, w, slot, value⟩ | ⟨tmp, -⟩ |
      ⟨-, ⟨name, fs, held⟩ | ⟨_, _, _, ty, -⟩, c, hc, eq⟩
    · have lt := Nat.lt_of_lt_of_le here (Nat.le_trans grown.size fresh)
      exact ⟨Nat.ne_of_gt lt, .inl (Nat.le_of_lt lt)⟩
    · have lt : b.2.ref.loc < m.store.size := eq ▸ frame.allocated c hc
      exact ⟨Nat.ne_of_lt lt, .inr (.inl ⟨owned, root, ⟨c, hc, eq⟩, entered.back lt slot value⟩)⟩
    · exact ⟨Nat.ne_of_gt (high _ (done.temps ▸ tmp)), .inl (Nat.le_of_lt (high _ (done.temps ▸ tmp)))⟩
    · have lt : b.2.ref.loc < m.store.size := eq ▸ frame.allocated c hc
      rcases entered.cells _ lt with kept | ⟨-, _, _, _, -, now, -, hv⟩
      · exact ⟨Nat.ne_of_lt lt, .inr (.inr ⟨name, fs, kept.symm.trans held⟩)⟩
      · rw [held] at now
        exact (hv.ne_struct (Option.some.inj now).symm).elim
    · exact absurd ty (notListParam (each prm (List.of_mem_zip hp).1) _)
  · intro t v _ changes keeps
    let self : Ref := ⟨m.store.size, []⟩
    let all := Pending.arg (.place self) :: ps
    have noTemp : ∀ p ∈ all, NoPendingTemp p := by
      intro p hp o num _
      rcases List.mem_cons.mp hp with rfl | mem
      · exact ⟨nofun, nofun⟩
      constructor <;> rintro rfl <;> exact loads _ mem
    have whole : ∀ (j : Nat) (q : Ref), all[j]? = some (Pending.arg (Arg.temp q)) → q.path = [] ∧
        ∃ w ty, t.store[q.loc]? = some w ∧ WholeValue prog ty w := by
      rintro (_ | j) q hq
      · cases hq
      have hp : ps[j]? = some (Pending.arg (Arg.temp q)) := hq
      obtain ⟨prm, mem⟩ := exists_zip_of_mem len (List.mem_of_getElem? hp)
      obtain ⟨-, root, ⟨S, hS⟩, w, slot, typed⟩ := pending prm _ mem
      have above := temps q.loc (by
        rw [← tempLocs_map s.store]
        exact temp_mem_tempLocs (k := j) (by simp [hp, pendingValue]))
      obtain ⟨name, fs, rfl⟩ := (show WholeValue prog (.struct S) w from hS ▸ typed).structShape
      exact ⟨root, _, _, (keeps _ (Nat.lt_of_lt_of_le here above.1) _ _ slot).trans slot, typed⟩
    have noWrite : ∀ arg ∈ all.map (pendingValue s.store), ∀ r back made, arg ≠ .tempWith r back made := by
      intro arg ha
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
      rcases List.mem_cons.mp hp with rfl | mem
      · exact fun _ _ _ h => by cases h
      obtain ⟨prm, held⟩ := exists_zip_of_mem len mem
      cases p with
      | arg a => exact fun r back made h => (pending prm _ held).noBack r back made (congrArg Pending.arg h)
      | _ => exact fun _ _ _ h => by cases h
    have cleanup := callEnd_temps (n := n) (env := env) (r := .value v) (discard := false)
      frame.noDeinit noTemp whole (by rw [tempLocs_map]; exact distinct) noWrite nofun
    simp only [callEnd, Interp.finishCall, all, madeBy_receiver, List.map_cons, pendingValue, tempLocs_map,
      tempLocs, Bool.false_eq_true, ite_false] at cleanup
    refine cleanup.weaken fun _ _ ⟨size, kept⟩ => ⟨changes.past size _ (fun i hi =>
      Nat.le_trans (Nat.le_of_lt here) (temps i hi).1) kept, kept _ ?_⟩
    exact fun mem => absurd (temps _ mem).1 (Nat.not_le.mpr here)
  · rintro _ t ⟨changes, v, slot, whole⟩
    simp only [take, lift_bind, lift_pure, bind_assoc, pure_bind]
    apply (readReceiver slot whole).bindExec
    refine (writeRoot slot v.blank).bind fun _ u wrote => ?_
    refine (dropEmptyRead prog n env u).bindExec (Executes.pure ⟨⟨v, rfl, whole⟩, wrote ▸ ?_⟩)
    refine ⟨by simpa using changes.size, fun i lt => ?_⟩
    simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_ne (Nat.ne_of_gt lt)]
    exact changes.changes i lt

end MojoGrimoire.Soundness
