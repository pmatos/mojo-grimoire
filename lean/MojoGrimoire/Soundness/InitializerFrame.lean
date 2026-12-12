import MojoGrimoire.Check.InitializerEntry
import MojoGrimoire.Soundness.InitializerCall
import MojoGrimoire.Soundness.ScalarFunctions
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

theorem ReceiverFrame.origins (frame : ReceiverFrame name ps s v) : RefFacts.VarOrigins s.vars := by
  intro w mem os mu sub temp alias
  rw [frame.vars, List.mem_append, List.mem_singleton] at mem
  rcases mem with mem | rfl
  · obtain ⟨p, _, rfl⟩ := List.mem_map.mp mem
    exact absurd alias (Check.paramState_notAlias p os mu sub temp)
  · rw [frame.out] at alias
    cases alias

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

/-- Every named scalar parameter still denotes the cell supplied at entry,
even when the caller supplied a mutable argument. -/
theorem ParamCells.receiverParam {p : Param} (cells : ParamCells prog ps m.store rest)
    (unique : ("self" :: ps.map Param.name).Nodup) (mem : p ∈ ps) (sc : scalarParam p = true)
    (name : Name) (loc : Nat) :
    ∃ b w, (receiverEnv name loc rest).lookup p.name = some b ∧
      partAt m.store b.ref = some w ∧ ScalarValue p.ty w := by
  obtain ⟨b, hb⟩ := exists_zip_of_mem_left cells.length.symm mem
  obtain ⟨named, r, w, bound, part, whole, -⟩ := cells.cells _ _ hb
  have distinct : ((receiverEnv name loc rest).map Prod.fst).Nodup := by
    simpa [receiverEnv, cells.names] using unique
  have got := lookup_of_mem distinct (List.mem_cons_of_mem _ (List.of_mem_zip hb).2)
  rw [named] at got
  exact ⟨b.2, w, got, by rw [bound]; exact part, whole.toScalar (scalarParam_parts sc).2⟩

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

end MojoGrimoire.Soundness
