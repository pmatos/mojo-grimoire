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
    ∀ w ∈ s.vars, ∀ os ss mu temp, w.access ≠ .alias os ss mu temp := by
  intro w mem
  rw [frame.vars, List.mem_append, List.mem_singleton] at mem
  rcases mem with mem | rfl
  · obtain ⟨p, _, rfl⟩ := List.mem_map.mp mem
    exact Check.paramState_notAlias p
  · rw [frame.out]
    simp

theorem ReceiverFrame.origins (frame : ReceiverFrame name ps s v) : RefFacts.VarOrigins s.vars :=
  fun w mem os ss mu temp alias => absurd alias (frame.noAlias w mem os ss mu temp)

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

/-- Supply the shared expression proof with the actual receiver cell.
Initialization is needed only for the path that a field operand reads. -/
theorem ReceiverFrame.operands {w : Value} (frame : ReceiverFrame name ps s v)
    (ok : checkProgram prog = .ok ()) (noDeinit : NoDeinit prog) (structs : PlainStructs prog)
    (ordinary : ∀ p ∈ ps, scalarParam p = true ∨ structParam prog p = true)
    (cells : ParamCells prog ps m.store rest) (away : ∀ b ∈ rest, b.2.ref.loc ≠ loc)
    (slot : m.store[loc]? = some w) (ready : ReceiverPathReady prog (.struct name) v.uninit w) :
    ScalarFrame prog m.store s.vars (receiverEnv name loc rest) true := by
  let fn : FunDecl := ⟨"__init__", ps, .noneType, [], none⟩
  have locals := ParamCells.frame (fd := fn) .flow cells ordinary
    (List.nodup_cons.mp frame.unique).2 noDeinit structs
  unfold funStart at locals
  simp only [bodyStates_initializer (fd := fn) rfl, fn] at locals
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
    PositionalRooted.start plain, ?_, noDeinit, structs⟩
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
