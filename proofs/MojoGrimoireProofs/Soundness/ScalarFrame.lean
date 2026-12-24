import MojoGrimoireProofs.Soundness.FrameLookup
import MojoGrimoireProofs.Soundness.FrameCell

/-!
Scalar frames relate the checker's list of variables to the
interpreter's environment by name. Each variable that is no reference has
an allocated cell. A local or a parameter passed by value is bound at
the root. A borrow can name a whole part of a struct cell, including
a mutable scalar field when `parts` is enabled. During construction,
the receiver occupies its own cell with whole values at initialized
paths. The checker
lists a function's parameters in the reverse of the order in which the
interpreter binds them, so the relation is by name, not by position.
Two such variables overlap only when both are `read` parameters, which the
function never changes, so an update of a variable that may change
changes no other one, including one that happens to hold a blank.

A reference bound with `ref` has no cell of its own. The frame records
that its binding is not owned and writes through, that it lies at one of
its origins unless it may point into a temporary (`RefFrame`), and that its origins start from variables
declared before it (`PositionalRooted`), whether or not they hold a value
yet. It records no value for it: a read through it recovers the
initialization of its origins from the checker (`checkedAliasVar`).
-/

namespace MojoGrimoire.Soundness

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp MojoGrimoire.Check.TypeCleanup

/-- An initialized list variable, no reference, holds a list of complete
scalars at its root. -/
theorem ScalarFrameAt.lookupList {parts building} {prog : Program} {vars : List VarState} {env : Env} {store : Array Value} {x : Name}
    {v : VarState} {u : Ty} (frame : ScalarFrameAt parts prog store vars env building)
    (found : vars.find? (·.name == x) = some v) (access : ScalarAccess v.access) (list : v.ty = .list u)
    (init : initialized v.uninit [] = true) :
    ∃ loc es cap, (∃ conv, env.lookup x = some (varBinding loc v conv)) ∧ store[loc]? = some (.list es cap) ∧
      es.Counted ∧ ∀ w ∈ es.toList, ScalarValue u w := by
  have name : v.name = x := eq_of_beq (List.find?_some (p := fun v : VarState => v.name == x) found)
  have localOnly : ∀ w, ¬ BorrowCell parts prog v w := by
    intro _ borrow
    have whole := borrow.whole
    rw [list] at whole
    cases whole with | scalar h => cases h
  obtain ⟨loc, w, lookup, slot, cell⟩ := frame.lookupRoot (List.mem_of_find?_eq_some found) access localOnly
  rw [name] at lookup
  have full := cell.full init
  rw [list] at full
  cases full with
  | scalar typed => cases typed
  | list _ counted typed => exact ⟨loc, _, _, lookup, slot, counted, typed⟩

/-- An overwrite keeps the frame, including whole parts of a receiver
that need not yet be readable at its root. -/
theorem ScalarFrameAt.overwrite {parts} {fields : List Ref} {building : Bool} {prog store other vars env outer} (frame : ScalarFrameAt parts prog store vars env building)
    (ext : OverwritesAt fields outer store other)
    (valid : fields = [] ∨ checkProgram prog = .ok () := by left; rfl) : ScalarFrameAt parts prog other vars env building := by
  refine ⟨frame.names, frame.distinct, fun v mem access => ?_, ?bindings, frame.apart, frame.refs,
    frame.positional, fun b mem => Nat.lt_of_lt_of_le (frame.allocated b mem) ext.size, frame.seen, frame.noDeinit, frame.structs⟩
  case bindings =>
    intro v mem access
    obtain ⟨b, found, extra⟩ := frame.refBindings v mem access
    refine ⟨b, found, ?_⟩
    cases building with
    | false => exact extra
    | true =>
      obtain ⟨out, direct, root, w, slot, never, read⟩ := extra
      rcases ext.changes _ (getElem?_eq_some_iff.mp slot).choose with same | ⟨_, ⟨t, _, _, prev, _, scalar, _⟩ | change⟩
      · exact ⟨out, direct, root, w, same.trans slot, never, read⟩
      · cases prev.symm.trans slot
        exact absurd scalar (never t)
      obtain ⟨s, _, gs, _, now⟩ := change.roots
      refine ⟨out, direct, root, _, now, (fun _ sc => by cases sc), ?_⟩
      intro q u path init
      obtain ⟨part, get, whole⟩ := read path init
      have held : partAt store ⟨b.ref.loc, q.map Step.field⟩ = some part := by simp [partAt, slot, get]
      simpa only [partAt, now, Option.bind_some] using ext.whole held whole (fun _ _ => valid)
  obtain ⟨⟨loc, path⟩, w, name, slot, ⟨root, cell⟩ | ⟨cell, s, fs, rootSlot⟩⟩ := frame.lookupAny mem access
  · dsimp only at root
    subst root
    rw [partAt_root] at slot
    rcases ext.changes loc (getElem?_eq_some_iff.mp slot).choose with same | ⟨_, ⟨_, _, w', old, now, hw, hw'⟩ | change⟩
    · exact ⟨⟨loc, []⟩, w, name, by rw [partAt_root, same, slot], .inl ⟨rfl, cell⟩⟩
    · rw [slot] at old
      cases old
      exact ⟨⟨loc, []⟩, w', name, by rw [partAt_root, now], .inl ⟨rfl, cell.overwrite hw hw'⟩⟩
    · obtain ⟨_, _, _, prev, _⟩ := change.roots
      exact absurd (Option.some.inj (slot.symm.trans prev)) (cell.notStruct _ _)
  · obtain ⟨next, held, whole⟩ := ext.whole slot cell.whole (fun _ _ => valid)
    exact ⟨⟨loc, path⟩, next, name, held, .inr ⟨⟨cell.kind, whole⟩, ext.root ⟨s, fs, rootSlot⟩⟩⟩

/-- The old addresses remain allocated and unchanged when a new local is allocated. -/
theorem ScalarFrameAt.push {parts} {prog store vars env} (frame : ScalarFrameAt parts prog store vars env) (w : Value) :
    ScalarFrameAt parts prog (store.push w) vars env :=
  frame.overwrite (Overwrites.push ([] : Env) store w)

/-- Allocating at the end of the store extends the matching frame. -/
theorem ScalarFrameAt.declare {parts} {prog store vars env v w} (frame : ScalarFrameAt parts prog store vars env)
    (fresh : ∀ u ∈ vars, u.name ≠ v.name) (cell : ScalarCell v w) :
    ScalarFrameAt parts prog (store.push w) (v :: vars) ((v.name, varBinding store.size v) :: env) := by
  have pushed := frame.push w
  have plain : isMark (v.name, varBinding store.size v) = false := isMark_ty fun none => by
    rcases cell.ty with (h | h) | ⟨_, h, -⟩ <;> exact absurd (h.symm.trans none) nofun
  have here : ((v.name, varBinding store.size v) :: env).lookup v.name = some (varBinding store.size v) := by
    simp [List.lookup]
  have past {u : VarState} (mem : u ∈ vars) :
      ((v.name, varBinding store.size v) :: env).lookup u.name = env.lookup u.name :=
    lookup_cons_ne (fresh u mem)
  have notRef : ¬ v.access matches .alias .. := by
    rcases cell.access with h | h | h <;> rw [h] <;> simp
  refine ⟨?_, ?_, fun u mem access => ?_, fun u mem access => ?_, ?_, ?_, ?_, fun b mem => ?_, fun x b at_ => ?_, frame.noDeinit, frame.structs⟩
  · simpa [named_cons plain] using frame.names.cons v.name
  · refine List.nodup_cons.mpr ⟨fun h => ?_, frame.distinct⟩
    obtain ⟨u, mem, eq⟩ := List.mem_map.mp h
    exact fresh u mem eq
  · rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨⟨store.size, []⟩, _, ⟨none, here⟩, by rw [partAt_root, Array.getElem?_push_size], .inl ⟨rfl, cell⟩⟩
    · obtain ⟨r, w', name, slot, old⟩ := pushed.lookupAny mem access
      exact ⟨r, w', name.imp fun _ h => (past mem).trans h, slot, old⟩
  · rcases List.mem_cons.mp mem with rfl | mem
    · exact absurd cell.access access
    · obtain ⟨b, found, ref⟩ := frame.refBindings u mem access
      exact ⟨b, (past mem).trans found, ref⟩
  · have newer {u : VarState} (mem : u ∈ vars) {a : Binding} (seenA : env.lookup u.name = some a) :
        store.size ≠ a.ref.loc := fun eq => by
      have below : a.ref.loc < store.size := frame.allocated _ (frame.bound mem seenA)
      omega
    intro u hu u' hu' ne a b seenA seenB pa pb over
    rcases List.mem_cons.mp hu with eu | old <;> rcases List.mem_cons.mp hu' with eu' | old'
    · exact absurd (by rw [eu, eu']) ne
    · subst eu
      rw [here] at seenA
      cases seenA
      exact absurd over.1 (newer old' ((past old').symm.trans seenB))
    · subst eu'
      rw [here] at seenB
      cases seenB
      exact absurd over.1.symm (newer old ((past old).symm.trans seenA))
    · rw [past old] at seenA
      rw [past old'] at seenB
      exact frame.apart u old u' old' ne a b seenA seenB pa pb over
  · refine frame.refs.push (List.find?_eq_none.mpr fun u mem eq => fresh u mem (eq_of_beq eq))
      (fun _ _ _ _ alias => absurd (by rw [alias]) notRef) (fun _ _ _ alias => absurd (by rw [alias]) notRef)
  · exact .cons (fun _ _ _ _ alias => absurd (by rw [alias]) notRef)
      (fun _ _ _ alias => absurd (by rw [alias]) notRef) (fun _ _ alias => absurd (by rw [alias]) notRef)
      frame.positional
  · rcases mem_named_cons mem with rfl | mem
    · simp [varBinding]
    · exact Nat.lt_of_lt_of_le (frame.allocated b mem) (by simp)
  · exact seen_cons plain frame.seen x b at_

/-- The mark that a body puts after its parameters changes nothing for them,
when none has its name. -/
theorem ScalarFrameAt.mark {parts} {prog store vars env} (frame : ScalarFrameAt parts prog store vars env)
    (free : ∀ v ∈ vars, v.name ≠ frameMark.1) : ScalarFrameAt parts prog store vars (frameMark :: env) := by
  have past {v : VarState} (mem : v ∈ vars) : (frameMark :: env).lookup v.name = env.lookup v.name :=
    lookup_cons_ne (free v mem)
  refine ⟨frame.names, frame.distinct, fun v mem access => ?_, fun v mem access => ?_, ?_, ?_, frame.positional,
    frame.allocated, fun x b at_ => ?_, frame.noDeinit, frame.structs⟩
  · obtain ⟨r, w, name, rest⟩ := frame.lookupAny mem access
    exact ⟨r, w, name.imp fun _ h => (past mem).trans h, rest⟩
  · obtain ⟨b, found, ref⟩ := frame.refBindings v mem access
    exact ⟨b, (past mem).trans found, ref⟩
  · intro v hv w hw ne a b seenA seenB
    exact frame.apart v hv w hw ne a b ((past hv).symm.trans seenA) ((past hw).symm.trans seenB)
  · exact frame.refs.sameLookup fun v mem => past mem
  · obtain ⟨v, mem, name⟩ := List.mem_map.mp
      (frame.names.mem_iff.mpr (List.mem_map_of_mem (f := Prod.fst) (lookup_mem at_)))
    have seen := past mem
    rw [show v.name = x from name] at seen
    exact seen.trans (frame.seen x b at_)

/-- Leaving a nested scope keeps the outer variables, `vars.drop k`, which
name the variables of the outer environment `env`, in the cells they had,
and each reference among them that may not point into a temporary at one
of its origins. -/
theorem ScalarFrameAt.exit {parts} {prog store vars new env} {outer : List VarState}
    (frame : ScalarFrameAt parts prog store vars (new ++ env)) (k : Nat)
    (names : (vars.drop k).map VarState.name = outer.map VarState.name)
    (start : (outer.map VarState.name).Perm ((named env).map Prod.fst)) :
    ScalarFrameAt parts prog store (vars.drop k) env := by
  have keep {v : VarState} (mem : v ∈ vars.drop k) : (new ++ env).lookup v.name = env.lookup v.name := by
    obtain ⟨e, inEnv, name⟩ := List.mem_map.mp (start.mem_iff.mp (names ▸ List.mem_map_of_mem mem))
    obtain ⟨whole, last⟩ := seen_suffix frame.envDistinct frame.seen inEnv
    rw [← name, whole, last]
  refine ⟨names ▸ start, ?_, fun v mem access => ?_, fun v mem access => ?_, ?_, ?_,
    frame.positional.drop k, fun b mem => ?_,
    fun x b at_ => (seen_suffix frame.envDistinct frame.seen (lookup_mem at_)).2, frame.noDeinit, frame.structs⟩
  · rw [List.map_drop]
    exact frame.distinct.sublist (List.drop_sublist _ _)
  · obtain ⟨r, w, name, slot, cell⟩ := frame.lookupAny (List.mem_of_mem_drop mem) access
    exact ⟨r, w, name.imp fun _ h => (keep mem).symm.trans h, slot, cell⟩
  · obtain ⟨b, found, ref⟩ := frame.refBindings v (List.mem_of_mem_drop mem) access
    exact ⟨b, (keep mem).symm.trans found, ref⟩
  · intro v hv w hw ne a b seenA seenB
    rw [← keep hv] at seenA
    rw [← keep hw] at seenB
    exact frame.apart v (List.mem_of_mem_drop hv) w (List.mem_of_mem_drop hw) ne a b seenA seenB
  · exact RefFrame.exit_positional frame.refs frame.positional k frame.distinct
      fun v mem => keep mem
  · exact frame.allocated b (by rw [named_append]; exact List.mem_append_right _ mem)

/-- Which borrowed parts and field writes are available to expressions.
The hypotheses for calls at a fuel also hold at smaller fuels, and
validate the declarations used to preserve whole struct values. -/
structure EvalContext (prog : Program) where
  parts : Bool
  fields : List Ref
  ready : Nat → Prop
  mono : ∀ {n k}, ready n → k ≤ n → ready k
  accepted : ∀ {n}, ready n → checkProgram prog = .ok ()

/-- Calls whose mutable arguments name scalar roots. -/
def EvalContext.scalar (prog : Program) : EvalContext prog :=
  ⟨false, [], SafeCalls prog, fun calls le => calls.mono le, fun calls => calls.accepted⟩

/-- At every fuel admitted by the context, the expression `e` runs
from every store where the frame of `vars` and `env` holds, and gives a value, an operand and a result of the type `t`. -/
def ScalarRunsAt (prog : Program) (ctx : EvalContext prog) (vars : List VarState) (env : Env) (e : Expr) (t : Ty) : Prop :=
  ∀ ⦃building : Bool⦄ fuel m, ctx.ready fuel → ScalarFrameAt ctx.parts prog m.store vars env building →
    ScalarEvaluationAt ctx.fields prog fuel env m e t

abbrev ScalarRuns (prog : Program) := ScalarRunsAt prog (.scalar prog)

/-- At every fuel admitted by the context, the expression `e` runs
from every store where the frame holds to a whole value of struct
type `t`, both as a result and as an operand. Both evaluations respect
the permitted field writes. -/
def StructRunsAt (prog : Program) (ctx : EvalContext prog) (vars : List VarState) (env : Env) (e : Expr) (t : Ty) : Prop :=
  ∀ ⦃building : Bool⦄ fuel m, ctx.ready fuel → ScalarFrameAt ctx.parts prog m.store vars env building →
    Executes (evalResult prog fuel env e) m
      (fun r s => (∃ v, r = .value v ∧ WholeValue prog t v) ∧ OverwritesAt ctx.fields env m.store s) ∧
    Executes (evalOperand prog fuel env e) m
      (fun o s => (∃ v, o = .val v ∧ WholeValue prog t v) ∧ OverwritesAt ctx.fields env m.store s)

abbrev StructRuns (prog : Program) := StructRunsAt prog (.scalar prog)

/-- The expression `e` of the type `t` runs: as a scalar expression when
`t` is a value type, and as a construction when it is a struct type. -/
def TypedRunsAt (prog : Program) (ctx : EvalContext prog) (vars : List VarState) (env : Env) (e : Expr) (t : Ty) : Prop :=
  (ValueTy t → ScalarRunsAt prog ctx vars env e t) ∧ (∀ S, t = .struct S → StructRunsAt prog ctx vars env e t)

abbrev TypedRuns (prog : Program) := TypedRunsAt prog (.scalar prog)

end MojoGrimoire.Soundness
