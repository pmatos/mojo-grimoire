import MojoGrimoire.Check.InitializerEntry
import MojoGrimoire.Soundness.InitializerCall
import MojoGrimoire.Soundness.ScalarParamState
import MojoGrimoire.Soundness.ScalarCheck
import MojoGrimoire.Soundness.ScalarCleanup
import MojoGrimoire.Check.RefWrites

/-!
The parameters of an initializer stay separate from the receiver.
Each write replaces the receiver's record at the end of the validation
frame, and changes just its cell at the head of the runtime environment.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- The runtime binding for the non-owned receiver. -/
def receiverEnv (name : Name) (loc : Nat) (rest : Env) : Env :=
  ("self", ⟨⟨loc, []⟩, false, .struct name, false⟩) :: rest

/-- The live frame just before a field assignment or the final exit. -/
structure ReceiverFrame (name : Name) (ps : List Param) (s : Check.State) (v : VarState) : Prop where
  vars : s.vars = ps.reverse.map paramState ++ [v]
  named : v.name = "self"
  typed : v.ty = .struct name
  out : v.access = .constructing
  strict : Strict s
  ending : s.stage = .ends
  unique : ("self" :: ps.map Param.name).Nodup
  quiet : s.allChecks = false

variable {prog : Program} {name : Name} {ps : List Param} {s : Check.State} {v : VarState}
  {rest : Env} {loc : Nat} {m : Machine}

theorem ReceiverFrame.skip (frame : ReceiverFrame name ps s v) :
    ∀ a ∈ ps.reverse.map paramState, a.name ≠ v.name := by
  intro a mem eq
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp mem
  exact (List.nodup_cons.mp frame.unique).1 (List.mem_map.mpr
    ⟨p, List.mem_reverse.mp hp, (paramState_name p).symm.trans (eq.trans frame.named)⟩)

theorem ReceiverFrame.found (frame : ReceiverFrame name ps s v) :
    s.vars.find? (·.name == "self") = some v := by
  have absent : (ps.reverse.map paramState).find? (·.name == v.name) = none := by
    simpa using frame.skip
  rw [frame.vars, ← frame.named]
  rw [List.find?_append, absent]
  simp

theorem ReceiverFrame.param (frame : ReceiverFrame name ps s v) {p : Param} (mem : p ∈ ps) :
    s.vars.find? (·.name == p.name) = some (paramState p) := by
  have names : (ps.reverse.map Param.name).Nodup := by
    rw [List.map_reverse]
    exact EntryPreservation.reverse_distinct (List.nodup_cons.mp frame.unique).2
  rw [frame.vars, List.find?_append, EntryPreservation.param_visible _ names p (List.mem_reverse.mpr mem)]
  rfl

/-- Neither the receiver nor an ordinary parameter is a local reference. -/
theorem ReceiverFrame.noAlias (frame : ReceiverFrame name ps s v) :
    ∀ w ∈ s.vars, ∀ os mu sub temp, w.access ≠ .alias os mu sub temp := by
  intro w mem
  rw [frame.vars, List.mem_append, List.mem_singleton] at mem
  rcases mem with mem | rfl
  · obtain ⟨p, _, rfl⟩ := List.mem_map.mp mem
    exact Check.paramState_notAlias p
  · rw [frame.out]
    simp

theorem ReceiverFrame.origins (frame : ReceiverFrame name ps s v) : RefFacts.VarOrigins s.vars :=
  fun w mem os mu sub temp alias => absurd alias (frame.noAlias w mem os mu sub temp)

theorem ReceiverFrame.reset (frame : ReceiverFrame name ps s v) :
    ReceiverFrame name ps {s with changes := []} v :=
  ⟨frame.vars, frame.named, frame.typed, frame.out, frame.strict, frame.ending, frame.unique, frame.quiet⟩

theorem ReceiverFrame.set {s' : Check.State} {w : VarState} (frame : ReceiverFrame name ps s v)
    (same : w.name = v.name) (typed : w.ty = v.ty) (out : w.access = v.access)
    (update : s' = {s with vars := setVar.go w s.vars, changes := s'.changes}) :
    ReceiverFrame name ps s' w := by
  rw [update]
  refine ⟨?_, same.trans frame.named, typed.trans frame.typed, out.trans frame.out, frame.strict,
    frame.ending, frame.unique, frame.quiet⟩
  simp only [frame.vars, SlotPreservation.replace_visible v w same _ [] frame.skip]

/-- Every named parameter still denotes the cell supplied at entry,
even when the caller supplied a mutable argument. -/
theorem ParamCells.receiverValue {p : Param} (cells : ParamCells prog ps m.store rest)
    (unique : ("self" :: ps.map Param.name).Nodup) (mem : p ∈ ps)
    (name : Name) (loc : Nat) :
    ∃ b w, (receiverEnv name loc rest).lookup p.name = some b ∧
      partAt m.store b.ref = some w ∧ ParamValue prog p.ty w := by
  obtain ⟨b, hb⟩ := exists_zip_of_mem_left cells.length.symm mem
  obtain ⟨named, r, w, bound, part, whole, -⟩ := cells.cells _ _ hb
  have distinct : ((receiverEnv name loc rest).map Prod.fst).Nodup := by
    simpa [receiverEnv, cells.names] using unique
  have got := lookup_of_mem distinct (List.mem_cons_of_mem _ (List.of_mem_zip hb).2)
  rw [named] at got
  exact ⟨b.2, w, got, by rw [bound]; exact part, whole⟩

/-- A scalar parameter holds a whole scalar. -/
theorem ParamCells.receiverParam {p : Param} (cells : ParamCells prog ps m.store rest)
    (unique : ("self" :: ps.map Param.name).Nodup) (mem : p ∈ ps) (sc : scalarParam p = true)
    (name : Name) (loc : Nat) :
    ∃ b w, (receiverEnv name loc rest).lookup p.name = some b ∧
      partAt m.store b.ref = some w ∧ ScalarValue p.ty w := by
  obtain ⟨b, w, got, part, whole⟩ := cells.receiverValue unique mem name loc
  exact ⟨b, w, got, part, whole.toScalar (scalarParam_parts sc).2⟩

/-- Replacing the receiver leaves all ordinary parameter cells intact. -/
theorem ParamCells.setReceiver {store : Array Value} (cells : ParamCells prog ps store rest)
    (away : ∀ b ∈ rest, b.2.ref.loc ≠ loc) (next : Value) :
    ParamCells prog ps (store.setIfInBounds loc next) rest := by
  refine ⟨cells.length, ?_, cells.apart⟩
  intro p b mem
  obtain ⟨name, r, w, bound, part, whole, root⟩ := cells.cells p b mem
  have ne := away b (List.of_mem_zip mem).2
  rw [bound] at ne
  have kept : (store.setIfInBounds loc next)[r.loc]? = store[r.loc]? :=
    Array.getElem?_setIfInBounds_ne (Ne.symm ne)
  refine ⟨name, r, w, bound, ?_, whole, ?_⟩
  · simpa only [partAt, kept] using part
  · simpa only [StructRoot, kept] using root

/-- Cleaning the initializer frame skips the receiver itself. -/
theorem destroyOwned_receiver (prog : Program) (fuel : Nat) (name : Name) (loc : Nat) (rest : Env) :
    destroyOwned prog fuel (receiverEnv name loc rest) = destroyOwned prog fuel rest := by
  cases fuel <;> simp [destroyOwned, receiverEnv, List.forM_append]

/-- The receiver cell cannot be one of the scalar cells changed by
expression evaluation, including when it holds the blank of an empty
struct. -/
theorem ReceiverPathReady.notScalar {pending : List Path} {w : Value}
    (ready : ReceiverPathReady prog (.struct name) pending w) (t : Ty) : ¬ ScalarValue t w := by
  cases ready.typed with
  | scalar value => cases value
  | _ => intro scalar; cases scalar

/-- Only ordinary parameter cells can change while evaluating an
expression in an initializer. -/
theorem Overwrites.withoutReceiver {old new : Array Value} {w : Value} {pending : List Path}
    (h : Overwrites (receiverEnv name loc rest) old new) (slot : old[loc]? = some w)
    (ready : ReceiverPathReady prog (.struct name) pending w) : Overwrites rest old new := by
  refine ⟨h.size, fun i lt => ?_⟩
  rcases h.cells i lt with same | ⟨⟨b, mem, eq⟩, t, before, after, prev, now, was, isNow⟩
  · exact .inl same
  rcases List.mem_cons.mp mem with rfl | mem
  · change loc = i at eq
    subst i
    cases prev.symm.trans slot
    exact absurd was (ready.notScalar t)
  exact .inr ⟨⟨b, mem, eq⟩, .inl ⟨t, before, after, prev, now, was, isNow⟩⟩

/-- Supply the shared expression proof with the actual receiver cell.
Initialization is needed only for the path that a field operand reads. -/
theorem ReceiverFrame.operands {w : Value} (frame : ReceiverFrame name ps s v)
    (ok : checkProgram prog = .ok ()) (noDeinit : NoDeinit prog)
    (ordinary : ∀ p ∈ ps, scalarParam p = true ∨ structParam prog p = true)
    (cells : ParamCells prog ps m.store rest) (away : ∀ b ∈ rest, b.2.ref.loc ≠ loc)
    (slot : m.store[loc]? = some w) (ready : ReceiverPathReady prog (.struct name) v.uninit w) :
    ScalarFrame prog m.store s.vars (receiverEnv name loc rest) true := by
  let fn : FunDecl := ⟨"__init__", ps, .noneType, [], none⟩
  have locals := ParamCells.frame (fd := fn) .flow cells ordinary
    (List.nodup_cons.mp frame.unique).2 noDeinit
  unfold funStart at locals
  have noOut : ∀ p ∈ fn.params, p.conv ≠ .out := by
    intro p mem h
    rcases ordinary p mem with scalar | struct
    · have conv := (Bool.and_eq_true_iff.mp scalar).1
      simp [h] at conv
    · have conv := (Bool.and_eq_true_iff.mp struct).1
      simp [h] at conv
  simp only [bodyStates_of_no_out prog fn noOut, fn] at locals
  have access : ∀ u ∈ ps.reverse.map paramState, ScalarAccess u.access := by
    intro u mem
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp mem
    rcases ordinary p (List.mem_reverse.mp hp) with scalar | struct
    · exact (paramState_scalar scalar).2.2.1
    · exact .inr (.inl (paramState_struct struct).2.2.1)
  have tail {u : VarState} (mem : u ∈ ps.reverse.map paramState) :
      (receiverEnv name loc rest).lookup u.name = rest.lookup u.name :=
    lookup_cons_ne (by rw [← frame.named]; exact frame.skip u mem)
  have here : (receiverEnv name loc rest).lookup v.name =
      some ⟨⟨loc, []⟩, false, .struct name, false⟩ := by rw [frame.named]; rfl
  have plain : ∀ u ∈ s.vars, ¬ u.access matches .alias .. := by
    intro u mem
    cases h : u.access <;> simp
    exact frame.noAlias u mem _ _ _ _ h
  have perm : (s.vars.map VarState.name).Perm ((receiverEnv name loc rest).map Prod.fst) := by
    rw [frame.vars, List.map_append]
    simp only [List.map_cons, List.map_nil, frame.named, receiverEnv]
    exact List.perm_append_comm.trans (locals.names.cons "self")
  have distinct : ((receiverEnv name loc rest).map Prod.fst).Nodup := by
    simpa [receiverEnv, cells.names] using frame.unique
  refine ⟨perm, perm.nodup_iff.mpr distinct, ?_, ?_, ?_, RefFrame.start plain _,
    PositionalRooted.start plain, ?_, noDeinit⟩
  · intro u mem scalar
    rw [frame.vars, List.mem_append, List.mem_singleton] at mem
    rcases mem with mem | rfl
    · rw [tail mem]
      exact locals.cells u mem scalar
    · simp [ScalarAccess, frame.out] at scalar
  · intro u mem other
    rw [frame.vars, List.mem_append, List.mem_singleton] at mem
    rcases mem with mem | rfl
    · exact absurd (access u mem) other
    · refine ⟨_, here, frame.out, rfl, rfl, w, slot, ready.notScalar, ?_⟩
      rw [frame.typed]
      exact fun path filled => ready.read ok path filled
  · intro a ha b hb ne ra rb la lb na nb over
    rw [frame.vars, List.mem_append, List.mem_singleton] at ha hb
    rcases ha with ha | rfl <;> rcases hb with hb | rfl
    · rw [tail ha] at la
      rw [tail hb] at lb
      exact locals.apart a ha b hb ne ra rb la lb na nb over
    · rw [tail ha] at la
      rw [here] at lb
      cases lb
      exact absurd over.1 (away _ (lookup_mem la))
    · rw [tail hb] at lb
      rw [here] at la
      cases la
      exact absurd over.1.symm (away _ (lookup_mem lb))
    · exact absurd rfl ne
  · intro b mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact (getElem?_eq_some_iff.mp slot).choose
    · exact locals.allocated b mem

end MojoGrimoire.Soundness
