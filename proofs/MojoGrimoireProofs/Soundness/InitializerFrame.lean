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

/-- The runtime binding for the non-owned receiver. -/
def receiverEnv (name : Name) (loc : Nat) (rest : Env) : Env :=
  ("self", ⟨⟨loc, []⟩, false, .struct name, false, some .out⟩) :: rest

variable {prog : Program} {name : Name} {ps : List Param} {s : Check.State} {v : VarState}
  {rest : Env} {loc : Nat} {m : Machine}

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

end MojoGrimoire.Soundness
