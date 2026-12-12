import MojoGrimoire.Soundness.ReceiverPath
import MojoGrimoire.Soundness.ScalarCallValue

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
    madeBy 0 [] (.arg (.place r) :: ps) = madeBy 1 [] ps := by
  simp [madeBy, List.range_succ_eq_map, List.flatMap_map, List.zipIdx_cons]

/-- Safety of a single initializer body at each smaller fuel. The ordinary
parameters are bound to whole values apart from the blank receiver. On
return there are no pending paths. Apart from completing that receiver,
the body may allocate cells, change its scalar parameters and clear owned
ones. Each borrowed parameter still holds a whole value. -/
def SafeInitializerBody (prog : Program) (sd : StructDecl) (fd : FunDecl) (fuel : Nat) : Prop :=
  ∀ n < fuel, ∀ (m : Machine) (rest : Env) (loc : Nat) (blank : Value),
    ParamCells prog fd.params.tail m.store rest →
    (∀ b ∈ rest, b.2.ref.loc ≠ loc) →
    m.store[loc]? = some blank →
    ReceiverPathReady prog (.struct sd.name) [[]] blank →
    blank.empty = !sd.fields.isEmpty →
    Executes (runBody prog n fd.origin.isSome
      (("self", ⟨⟨loc, []⟩, false, .struct sd.name, false⟩) :: rest) (initReturns fd).body) m
      (fun _ store => ∃ v, ReceiverPathReady prog (.struct sd.name) [] v ∧
        Confined rest rest (m.store.setIfInBounds loc v) store ∧ Borrowed prog rest store)

/-- A read of the completed receiver at the root of its cell succeeds
without changing the store. -/
theorem readReceiver {prog : Program} {s : Name} {m : Machine} {loc : Nat} {v : Value}
    (slot : m.store[loc]? = some v) (whole : WholeValue prog (.struct s) v) :
    ReadOnly (readRef ⟨loc, []⟩) m v := by
  unfold readRef readValue
  refine (inspectPart (r := ⟨loc, []⟩) slot (w := v) rfl).bind ?_
  simp only [whole.initialized, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  exact ReadOnly.pure _ _

/-- Calling the initializer with the fresh receiver followed by the loaded
arguments. The first read is part of the call itself. The finalizer sees
the same receiver and every temporary that held a struct. -/
theorem callInitializer {prog : Program} {sd : StructDecl} {fd : FunDecl} {params : List Param}
    {env : Env} {base : Array Value} {m : Machine} {args : List Arg} {blank : Value}
    {fin : Result → List Arg → EvalM Unit} {fuel : Nat}
    (ok : checkProgram prog = .ok ())
    (signature : fd.params = ⟨.out, "self", .struct sd.name⟩ :: params)
    (safe : SafeInitializerBody prog sd fd fuel)
    (entry : m.store[base.size]? = some blank)
    (shape : InitializerValue prog (.struct sd.name) blank)
    (empty : blank.empty = !sd.fields.isEmpty)
    (grown : Overwrites env base m.store)
    (bind : Executes (bindParams prog (fuel - 1) params args) m (fun rest store =>
      ParamCells prog params store rest ∧ Overwrites [] m.store store ∧
      ∀ b ∈ rest, b.2.ref.loc ≠ base.size ∧ (base.size ≤ b.2.ref.loc ∨
        (b.2.owned = false ∧ b.2.ref.path = [] ∧ (∃ c ∈ env, c.2.ref.loc = b.2.ref.loc) ∧
          ∃ w, base[b.2.ref.loc]? = some w ∧ ScalarValue b.2.ty w) ∨ StructRoot base b.2.ref)))
    (finish : ∀ (t : Machine) v, WholeValue prog (.struct sd.name) v → Overwrites env base t.store →
      (∀ i, base.size < i → ∀ s fs, m.store[i]? = some (.struct s fs) → t.store[i]? = m.store[i]?) →
      Executes (fin (.value v) (.place ⟨base.size, []⟩ :: args)) t (fun _ store =>
        Overwrites env base store ∧ store[base.size]? = t.store[base.size]?)) :
    Executes (callFun prog fuel (initReturns fd) (.place ⟨base.size, []⟩ :: args) fin) m
      (fun _ store => Overwrites env base store ∧
        ∃ v, store[base.size]? = some v ∧ WholeValue prog (.struct sd.name) v) := by
  cases fuel with
  | zero => exact Executes.out _ _
  | succ n =>
    rw [callFun]
    apply Executes.nested 1
    have head : (initReturns fd).params = ⟨.out, "self", .struct sd.name⟩ :: params := signature
    rw [head]
    apply (bindOutReceiver (s := sd.name) (r := ⟨base.size, []⟩) bind).bind
    rintro _ u ⟨rest, rfl, cells, bound, locations⟩
    have away := fun b hb => (locations b hb).1
    have lt := (getElem?_eq_some_iff.mp entry).choose
    have slot := (bound.outside lt (by simp)).trans entry
    apply (safe n (Nat.lt_succ_self n) u rest base.size blank (by simpa [signature] using cells)
      away slot (.blank shape) empty).bind
    rintro r t ⟨v, ready, body, borrowed⟩
    have whole := ready.whole ok
    have below := Nat.lt_of_lt_of_le lt bound.size
    have filled : t.store[base.size]? = some v := by
      rw [body.outside _ (by simpa using below) away]
      simp [below]
    have first : ReadOnly (outResult prog (initReturns fd)
        (("self", ⟨⟨base.size, []⟩, false, .struct sd.name, false⟩) :: rest) r) t (.value v) := by
      simp only [outResult, head, List.find?_cons, beq_self_eq_true, List.lookup]
      exact (readReceiver filled whole).bind (ReadOnly.pure _ _)
    apply first.bindExec
    have before := (grown.trans (bound.mono (by simp))).past
      (by simp : (u.store.setIfInBounds base.size v).size = u.store.size)
      [base.size] (by simp) (fun i ne => Array.getElem?_setIfInBounds_ne (Ne.symm (by simpa using ne)))
    have changes := body.overwrites_bound borrowed before (fun b hb => (locations b hb).2) cells.plain
    refine (finish t v whole changes ?_).bind fun _ _ result =>
      Executes.pure ⟨result.1, v, result.2.trans filled, whole⟩
    intro i high s fs held
    have same := bound.keepsStruct (getElem?_eq_some_iff.mp held).choose held
    have other : (u.store.setIfInBounds base.size v)[i]? = m.store[i]? :=
      (Array.getElem?_setIfInBounds_ne (Nat.ne_of_lt high)).trans same
    exact (body.structs i (getElem?_eq_some_iff.mp (other.trans held)).choose s fs
      (other.trans held)).trans other

/-- A construction whose initializer satisfies the body contract gives a
whole struct and can overwrite only the caller's scalar variables. -/
theorem evalInitializer {prog : Program} {sd : StructDecl} {fd : FunDecl} {params : List Param}
    {vars : List VarState} {env : Env} {m : Machine} {args : List Expr} {n : Nat}
    (ok : checkProgram prog = .ok ()) (found : findStruct prog sd.name = some sd)
    (init : sd.init = some fd) (signature : fd.params = ⟨.out, "self", .struct sd.name⟩ :: params)
    (each : ∀ prm ∈ params, scalarParam prm = true ∨ structParam prog prm = true)
    (argsRun : ArgsRun prog vars env {fd with params} args)
    (calls : SafeCalls prog n) (safe : SafeInitializerBody prog sd fd n)
    {building : Bool} (frame : ScalarFrame prog m.store vars env building) :
    Executes (evalCall prog (n + 1) env (.call sd.name args) [] [] [] false) m
      (fun r store => (∃ v, r = .value v ∧ WholeValue prog (.struct sd.name) v) ∧
        Overwrites env m.store store) := by
  simp only [evalCall, found, init, List.isEmpty_nil, ite_true, List.filter_nil, Bool.false_and,
    Bool.false_eq_true, ite_false, signature, List.tail_cons]
  apply Executes.nested 1
  rw [← bind_assoc]
  apply (allocateInitializer_of_check ok found).bind
  rintro _ a ⟨rfl, existing, blank, entry, shape, empty⟩
  have allocated := existing.overwrites env
  apply (evalArgs_typed params args [] n a each argsRun.arity argsRun.typed argsRun.places
    argsRun.runs calls (frame.overwrite allocated)).bind
  rintro ps s ⟨_, rfl, len, pending, locs, grown, distinct, temps, noBack⟩
  have loads : ∀ p ∈ ps, PendingLoads s.store p := by
    intro p mem
    obtain ⟨prm, hp⟩ := exists_zip_of_mem len mem
    exact (pending prm p hp).loadsTyped (each prm (List.of_mem_zip hp).1)
  apply (loadArgs_loads loads prog n env).bindExec
  apply (dropEmptyRead prog n env s).bindExec
  have here : m.store.size < a.store.size := (getElem?_eq_some_iff.mp entry).choose
  have current := (grown.outside here (fun b hb => Nat.ne_of_lt (frame.allocated b hb))).trans entry
  refine (callInitializer ok signature safe current shape empty (allocated.trans grown) ?_ ?_).bind ?_
  · have noOut : ∀ prm ∈ params, prm.conv ≠ .out := by
      intro prm mem
      have valid : ArgParam prog prm := (each prm mem).elim ArgParam.scalar ArgParam.struct
      rcases valid.1 with h | h | h <;> simp [h]
    have namedMut (i) (hi : i ∈ argLocs params (ps.map (pendingValue s.store))) :
        ∃ c ∈ env, c.2.ref.loc = i := by
      rw [argLocs_map, locs] at hi
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hi
      obtain ⟨b, hb⟩ := mutNames_bound argsRun frame hx
      exact ⟨_, lookup_mem hb, by simp [cellOf, hb]⟩
    have low (i) (hi : i ∈ argLocs params (ps.map (pendingValue s.store))) : i < m.store.size := by
      obtain ⟨b, hb, rfl⟩ := namedMut i hi
      exact frame.allocated _ hb
    have high (i) (hi : i ∈ tempLocs (ps.map (pendingValue s.store))) : m.store.size < i :=
      Nat.lt_of_lt_of_le here (temps i (by rwa [tempLocs_map] at hi)).1
    refine (bindParams_scalar (n - 1) s noOut (by simp [len])
      (pendingValues_args (fun q mem => (each q mem).imp_right structParam_ty) pending)
      (by rw [argLocs_map, locs]; exact argLocs_nodup argsRun frame) (by rwa [tempLocs_map])
      (fun i hi inArgs => absurd (high i hi) (Nat.not_lt.mpr (Nat.le_of_lt (low i inArgs))))
      (fun i hi b hb => Nat.ne_of_lt (Nat.lt_trans (frame.allocated b hb) (high i hi)))).weaken ?_
    rintro rest store ⟨cells, bound, past, -⟩
    have entered := allocated.trans grown
    refine ⟨cells, bound, fun b hb => ?_⟩
    obtain ⟨prm, hp⟩ := exists_zip_of_mem cells.length hb
    rcases past prm b hp with fresh | ⟨inArgs, owned, root, w, slot, typed⟩ | ⟨tmp, -⟩ |
      ⟨-, ⟨name, fs, held⟩, c, hc, eq⟩
    · have lt := Nat.lt_of_lt_of_le here (Nat.le_trans grown.size fresh)
      exact ⟨Nat.ne_of_gt lt, .inl (Nat.le_of_lt lt)⟩
    · exact ⟨Nat.ne_of_lt (low _ inArgs),
        .inr (.inl ⟨owned, root, namedMut _ inArgs, entered.back (low _ inArgs) slot typed⟩)⟩
    · exact ⟨Nat.ne_of_gt (high _ tmp), .inl (Nat.le_of_lt (high _ tmp))⟩
    · have lt : b.2.ref.loc < m.store.size := eq ▸ frame.allocated c hc
      rcases entered.cells _ lt with kept | ⟨-, _, _, _, -, now, -, hv⟩
      · exact ⟨Nat.ne_of_lt lt, .inr (.inr ⟨name, fs, kept.symm.trans held⟩)⟩
      · rw [held] at now
        exact (hv.ne_struct (Option.some.inj now).symm).elim
  · intro t v _ changes keeps
    let self : Ref := ⟨m.store.size, []⟩
    let all := Pending.arg (.place self) :: ps
    have noTemp : ∀ p ∈ all, NoPendingTemp p := by
      intro p hp o num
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
    have noWrite : ∀ arg ∈ all.map (pendingValue s.store), ∀ b r, arg ≠ .tempBack b r := by
      intro arg ha
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
      rcases List.mem_cons.mp hp with rfl | mem
      · exact fun _ _ h => by cases h
      cases p with
      | arg a => exact fun b r h => noBack _ mem b r (congrArg Pending.arg h)
      | _ => exact fun _ _ h => by cases h
    have cleanup := callEnd_temps (n := n) (env := env) (r := .value v) (discard := false)
      frame.noDeinit noTemp whole (by rw [tempLocs_map]; exact distinct) noWrite nofun
    simp only [callEnd, all, madeBy_receiver, List.map_cons, pendingValue, tempLocs_map,
      tempLocs, Bool.false_eq_true, ite_false] at cleanup
    refine cleanup.weaken fun _ _ ⟨size, kept⟩ => ⟨changes.past size _ (fun i hi =>
      Nat.le_trans (Nat.le_of_lt here) (temps i hi).1) kept, kept _ ?_⟩
    exact fun mem => absurd (temps _ mem).1 (Nat.not_le.mpr here)
  · rintro _ t ⟨changes, v, slot, whole⟩
    apply (readReceiver slot whole).bindExec
    simp only [pure_bind]
    exact (dropEmptyRead prog n env t).bindExec (Executes.pure ⟨⟨v, rfl, whole⟩, changes⟩)

end MojoGrimoire.Soundness
