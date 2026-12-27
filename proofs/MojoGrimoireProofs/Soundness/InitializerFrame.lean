import MojoGrimoireProofs.Check.InitializerEntry
import MojoGrimoireProofs.Soundness.InitializerCall
import MojoGrimoireProofs.Soundness.ScalarParamState
import MojoGrimoireProofs.Soundness.ScalarCheck
import MojoGrimoireProofs.Soundness.ScalarCleanup
import MojoGrimoireProofs.Check.RefWrites

/-!
The parameters of an initializer stay separate from the receiver.
Each write replaces the receiver's record at the end of the validation
frame, and changes just its cell at the head of the runtime environment.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- The variables of an initializer's body at its start: the mark of the
body, the receiver, which it does not own, and the parameters. -/
def receiverEnv (name : Name) (loc : Nat) (rest : Env) : Env :=
  frameMark :: ("self", ⟨⟨loc, []⟩, false, .struct name, false, some .out⟩) :: rest

/-- A parameter of an initializer is found past the mark and the receiver. -/
theorem lookup_receiver {name x : Name} {loc : Nat} {rest : Env} (notSelf : x ≠ "self")
    (unmarked : x ≠ frameMark.1) : (receiverEnv name loc rest).lookup x = rest.lookup x :=
  (lookup_cons_ne unmarked).trans (lookup_cons_ne notSelf)

/-- The mark, the receiver and the parameters have distinct names. -/
theorem markedNames {ps : List Param} (unmarked : ∀ p ∈ ps, p.name ≠ frameMark.1)
    (unique : ("self" :: ps.map Param.name).Nodup) : (frameMark.1 :: "self" :: ps.map Param.name).Nodup := by
  refine List.nodup_cons.mpr ⟨fun mem => ?_, unique⟩
  rcases List.mem_cons.mp mem with self | mem
  · exact absurd self (by decide)
  · obtain ⟨p, mem, eq⟩ := List.mem_map.mp mem
    exact unmarked p mem eq

/-- The frame between two statements of an initializer's body, whether or
not the statements before can end there. No part of the receiver has been moved out. -/
structure ReceiverFrame (name : Name) (ps : List Param) (s : Check.State) (v : VarState) : Prop where
  vars : s.vars = ps.reverse.map paramState ++ [v]
  named : v.name = "self"
  typed : v.ty = .struct name
  out : v.access = .constructing
  flow : s.phase = .flow
  ending : s.stage = .ends
  unique : (frameMark.1 :: "self" :: ps.map Param.name).Nodup
  quiet : errorEdges s = (false, [], builtinErrorType, false)
  views : ∀ p ∈ ps, (∀ u k, p.ty ≠ .listIter u (.view k)) ∧ holdsPointer p.ty = false
  bare : holdsPointer (.struct name) = false
  still : v.moved = []

variable {prog : Program} {name : Name} {ps : List Param} {s : Check.State} {v : VarState}
  {rest : Env} {loc : Nat} {m : Machine}

/-- At a reachable statement the checker validates initialization. -/
theorem ReceiverFrame.strict (frame : ReceiverFrame name ps s v) (live : s.live = true) : Strict s :=
  ⟨live, frame.flow⟩

theorem ReceiverFrame.mode (frame : ReceiverFrame name ps s v) : ScalarMode s := ⟨.inl frame.flow, frame.quiet⟩

theorem ReceiverFrame.skip (frame : ReceiverFrame name ps s v) :
    ∀ a ∈ ps.reverse.map paramState, a.name ≠ v.name := by
  intro a mem eq
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp mem
  exact (List.nodup_cons.mp (List.nodup_cons.mp frame.unique).2).1 (List.mem_map.mpr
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
    exact EntryPreservation.reverse_distinct (List.nodup_cons.mp (List.nodup_cons.mp frame.unique).2).2
  rw [frame.vars, List.find?_append, EntryPreservation.param_visible _ names p (List.mem_reverse.mpr mem)]
  rfl

/-- Neither the receiver nor an ordinary parameter is a local reference. -/
theorem ReceiverFrame.noAlias (frame : ReceiverFrame name ps s v) :
    ∀ w ∈ s.vars, ∀ os ss mu temp, w.access ≠ .alias os ss mu temp := by
  intro w mem
  rw [frame.vars, List.mem_append, List.mem_singleton] at mem
  rcases mem with mem | rfl
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp mem
    exact Check.paramState_notAlias p (frame.views p (List.mem_reverse.mp hp)).1
  · rw [frame.out]
    simp

theorem ReceiverFrame.origins (frame : ReceiverFrame name ps s v) : RefFacts.VarOrigins s.vars :=
  ⟨fun w mem os ss mu temp alias => absurd alias (frame.noAlias w mem os ss mu temp), fun w mem => by
    rw [frame.vars, List.mem_append, List.mem_singleton] at mem
    rcases mem with mem | rfl
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp mem
      rw [Check.paramState_ty]
      exact (frame.views p (List.mem_reverse.mp hp)).2
    · rw [frame.typed]
      exact frame.bare⟩

theorem ReceiverFrame.reset (frame : ReceiverFrame name ps s v) (changes : ChangeLog) :
    ReceiverFrame name ps {s with changes} v :=
  ⟨frame.vars, frame.named, frame.typed, frame.out, frame.flow, frame.ending, frame.unique, frame.quiet, frame.views, frame.bare, frame.still⟩

theorem ReceiverFrame.set {s' : Check.State} {w : VarState} (frame : ReceiverFrame name ps s v)
    (same : w.name = v.name) (typed : w.ty = v.ty) (out : w.access = v.access) (still : w.moved = [])
    (update : s' = {s with vars := setVar.go w s.vars, changes := s'.changes}) :
    ReceiverFrame name ps s' w := by
  rw [update]
  refine ⟨?_, same.trans frame.named, typed.trans frame.typed, out.trans frame.out, frame.flow,
    frame.ending, frame.unique, frame.quiet, frame.views, frame.bare, still⟩
  simp only [frame.vars, SlotPreservation.replace_visible v w same _ [] frame.skip]

/-- Every named parameter still denotes the cell supplied at entry,
even when the caller supplied a mutable argument. -/
theorem ParamCells.receiverValue {p : Param} (cells : ParamCells prog ps m.store rest)
    (unique : (frameMark.1 :: "self" :: ps.map Param.name).Nodup) (mem : p ∈ ps)
    (name : Name) (loc : Nat) :
    ∃ b w, (receiverEnv name loc rest).lookup p.name = some b ∧
      partAt m.store b.ref = some w ∧ ParamValue prog p.ty w := by
  obtain ⟨b, hb⟩ := exists_zip_of_mem_left cells.length.symm mem
  obtain ⟨named, r, w, bound, part, whole, -⟩ := cells.cells _ _ hb
  have distinct : ((receiverEnv name loc rest).map Prod.fst).Nodup := by
    simpa [receiverEnv, cells.names] using unique
  have got := lookup_of_mem distinct (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.of_mem_zip hb).2))
  rw [named] at got
  exact ⟨b.2, w, got, by rw [bound]; exact part, whole⟩

/-- A scalar parameter holds a whole scalar. -/
theorem ParamCells.receiverParam {p : Param} (cells : ParamCells prog ps m.store rest)
    (unique : (frameMark.1 :: "self" :: ps.map Param.name).Nodup) (mem : p ∈ ps) (sc : scalarParam p = true)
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
  cases fuel <;> simp [destroyOwned, receiverEnv, frameMark, List.forM_append]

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
  rcases mem_named_cons (named_mark _ ▸ mem) with rfl | mem
  · change loc = i at eq
    subst i
    cases prev.symm.trans slot
    exact absurd was (ready.notScalar t)
  exact .inr ⟨⟨b, mem, eq⟩, .inl ⟨t, before, after, prev, now, was, isNow⟩⟩

/-- Supply the shared expression proof with the actual receiver cell.
Initialization is needed only for the path that a field operand reads. -/
theorem ReceiverFrame.operands {w : Value} (frame : ReceiverFrame name ps s v)
    (ok : checkProgram prog = .ok ()) (noDeinit : NoDeinit prog) (structs : PlainStructs prog)
    (ordinary : ∀ p ∈ ps, scalarParam p = true ∨ structParam prog p = true)
    (cells : ParamCells prog ps m.store rest) (away : ∀ b ∈ rest, b.2.ref.loc ≠ loc)
    (slot : m.store[loc]? = some w) (ready : ReceiverPathReady prog (.struct name) v.uninit w) :
    ScalarFrame prog m.store s.vars (receiverEnv name loc rest) true := by
  let fn : FunDecl := ⟨"__init__", ps, .noneType, [], none, false⟩
  have noOut : ∀ p ∈ fn.params, p.conv ≠ .out := by
    intro p mem h
    rcases ordinary p mem with param | param
    · have hc := (Bool.and_eq_true_iff.mp param).1
      simp [h] at hc
    · have hc := (Bool.and_eq_true_iff.mp param).1
      simp [h] at hc
  have locals := ParamCells.frame (fd := fn) .flow cells ordinary
    (List.nodup_cons.mp (List.nodup_cons.mp frame.unique).2).2 noDeinit structs
  unfold funStart at locals
  rw [bodyStates_of_no_out prog fn noOut] at locals
  simp only [fn] at locals
  have access : ∀ u ∈ ps.reverse.map paramState, ScalarAccess u.access := by
    intro u mem
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp mem
    rcases ordinary p (List.mem_reverse.mp hp) with scalar | struct
    · exact (paramState_scalar scalar).2.2.1
    · exact .inr (.inl (paramState_struct struct).2.2.1)
  have tail {u : VarState} (mem : u ∈ ps.reverse.map paramState) :
      (receiverEnv name loc rest).lookup u.name = rest.lookup u.name :=
    lookup_receiver (by rw [← frame.named]; exact frame.skip u mem) (by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp mem
      rw [paramState_name]
      exact fun eq => (List.nodup_cons.mp frame.unique).1 (List.mem_cons_of_mem _
        (eq ▸ List.mem_map_of_mem (List.mem_reverse.mp hp))))
  have here : (receiverEnv name loc rest).lookup v.name =
      some ⟨⟨loc, []⟩, false, .struct name, false, some .out⟩ := by rw [frame.named]; rfl
  have plain : ∀ u ∈ s.vars, ¬ u.access matches .alias .. := by
    intro u mem
    cases h : u.access <;> simp
    exact frame.noAlias u mem _ _ _ _ h
  have whole : Soundness.named (receiverEnv name loc rest) = (receiverEnv name loc rest).tail := by
    rw [receiverEnv, named_mark, named_cons (isMark_ty (by simp)), cells.named]
    rfl
  have perm : (s.vars.map VarState.name).Perm ((receiverEnv name loc rest).tail.map Prod.fst) := by
    rw [frame.vars, List.map_append]
    simp only [List.map_cons, List.map_nil, frame.named, receiverEnv, List.tail_cons]
    exact List.perm_append_comm.trans ((cells.named ▸ locals.names).cons "self")
  have distinct : ((receiverEnv name loc rest).tail.map Prod.fst).Nodup := by
    simpa [receiverEnv, cells.names] using (List.nodup_cons.mp frame.unique).2
  refine ⟨by rw [whole]; exact perm, perm.nodup_iff.mpr distinct, ?_, ?_, ?_, RefFrame.start plain _,
    PositionalRooted.start plain, ?_, fun x b at_ => ?_, noDeinit, structs⟩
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
    · refine ⟨_, here, frame.out, ⟨rfl, frame.typed.symm⟩, rfl, w, slot, ready.notScalar, ?_⟩
      rw [frame.typed]
      exact fun path filled => ready.read ok structs path filled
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
    rcases mem_named_cons (named_mark _ ▸ mem) with rfl | mem
    · exact (getElem?_eq_some_iff.mp slot).choose
    · exact locals.allocated b mem
  · rw [whole] at at_
    have mem : x ∈ "self" :: ps.map Param.name := cells.names ▸ List.mem_map_of_mem (f := Prod.fst) (lookup_mem at_)
    exact (lookup_cons_ne fun eq => (List.nodup_cons.mp frame.unique).1 (show frameMark.1 ∈ "self" :: ps.map Param.name by
      rw [show frameMark.1 = "$frame" from rfl, ← eq]; exact mem)).trans at_

end MojoGrimoire.Soundness
