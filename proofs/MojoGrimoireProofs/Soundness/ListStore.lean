import MojoGrimoireProofs.Soundness.ListIndex
import MojoGrimoireProofs.Soundness.ScalarLocals

/-! Replacing a scalar list cell, appending, popping and storing
at a fixed index update one list root and preserve the other cells. Only writable variables may change a list. An `Int` literal is stored as an `Int`. -/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- The buffer of a list, by which a program finds its memory, holds none of
its elements. -/
theorem toList_buffer (es : Storage Value) (b : Nat) : ({es with buffer := b} : Storage Value).toList = es.toList := by
  rw [Storage.toList_eq, Storage.toList_eq]
  rfl

theorem counted_buffer {es : Storage Value} (counted : es.Counted) (b : Nat) :
    ({es with buffer := b} : Storage Value).Counted := by
  unfold Storage.Counted
  rw [toList_buffer]
  exact counted

/-- Reading a complete scalar changes nothing. -/
theorem readScalarValue {m : Machine} {u : Ty} {v : Value} (scalar : ScalarValue u v) :
    ReadOnly (readValue v) m v := by
  cases scalar <;> exact ReadOnly.pure _ _

/-- A scalar `Int`, from a variable or a literal, is read as an integer. -/
theorem ScalarValue.asInt {v : Value} (h : ScalarValue .int v) : ∃ k, asInt v = pure k := by
  cases h <;> exact ⟨_, rfl⟩

/-- Appending to a list rewrites just its root and gives `None`. -/
theorem appendRoot {m : Machine} {loc : Nat} {es : Storage Value} {cap : Nat}
    (slot : m.store[loc]? = some (.list es cap)) (v : Value) :
    Executes (listMethodOn ⟨loc, []⟩ es cap "append" [v]) m
      (fun r store => r = .value .none ∧
        store = m.store.set! loc (.refilled es cap (es.push v) (grownCapacity cap (es.length + 1)))) := by
  unfold listMethodOn
  exact (writeRoot slot (.refilled es cap (es.push v) _)).bind fun _ _ stored => Executes.pure ⟨rfl, stored⟩

/-- Popping the last element yields its scalar and rewrites just the list
root. If the list is empty, the operation stops out of bounds. -/
theorem popLastRoot {m : Machine} {loc : Nat} {es : Storage Value} {cap : Nat} {u : Ty}
    (slot : m.store[loc]? = some (.list es cap)) (typed : ∀ w ∈ es.toList, ScalarValue u w) :
    Executes (listMethodOn ⟨loc, []⟩ es cap "pop" []) m
      (fun r store => Returns u r ∧ store = m.store.set! loc (.list (es.take (es.length - 1)) cap)) := by
  unfold listMethodOn
  cases last : es[es.length - 1]? with
  | none => exact Executes.outOfBounds _ _
  | some v =>
    have scalar := typed v (mem_of_getElem? last)
    apply (readScalarValue scalar).bindExec
    exact (writeRoot slot (.list (es.take (es.length - 1)) cap)).bind fun _ _ stored =>
      Executes.pure ⟨⟨v, rfl, scalar.valueOf⟩, stored⟩

/-- Popping at an integer index yields the scalar at that index and
rewrites just the list root. An out-of-bounds index ends the run there. -/
theorem popIndexRoot {m : Machine} {loc : Nat} {es : Storage Value} {cap : Nat} {u : Ty}
    (slot : m.store[loc]? = some (.list es cap)) (typed : ∀ w ∈ es.toList, ScalarValue u w) (k : Value)
    (index : ScalarValue .int k) :
    Executes (listMethodOn ⟨loc, []⟩ es cap "pop" [k]) m
      (fun r store => Returns u r ∧ ∃ j, j < es.length ∧
        store = m.store.set! loc (.refilled es cap (.ofList (es.toList.eraseIdx j)))) := by
  obtain ⟨i, asI⟩ := index.asInt
  unfold listMethodOn
  simp only [asI, pure_bind]
  refine (positionRuns es.length i m).bind fun j state ⟨lt, same⟩ => ?_
  cases get : es[j]? with
  | none => exact Executes.outOfBounds _ _
  | some v =>
    have scalar := typed v (mem_of_getElem? get)
    apply (readScalarValue scalar).bindExec
    exact (writeRoot (same.symm ▸ slot) (.refilled es cap (.ofList (es.toList.eraseIdx j)))).bind fun _ _ stored =>
      Executes.pure ⟨⟨v, rfl, scalar.valueOf⟩, j, lt, stored.trans (by rw [same])⟩

/-- Assigning an in-bounds scalar element stores a list with the element
replaced, leaving the other cells unchanged. -/
theorem writeListElem {m : Machine} {loc : Nat} {es : Storage Value} {cap j : Nat}
    (slot : m.store[loc]? = some (.list es cap)) (lt : j < es.length) (w : Value) :
    Executes (writeRef ⟨loc, [.elem j]⟩ w) m
      (fun _ store => store = m.store.set! loc (.list (es.set j w) cap)) := by
  have set : (Value.list es cap).put [.elem j] w = some (.list (es.set j w) cap) := by
    simp [Value.put, lt]
  intro depth writable
  rw [runLift, writeRun (r := ⟨loc, [.elem j]⟩) (m := {m with depth, deferred := []}) slot set writable]
  exact ⟨⟨rfl, rfl, writable⟩, rfl⟩

/-- Replacing the first occurrence of an already found variable with
itself leaves the frame's variable list as it was. -/
theorem setVar_found_self {vars : List VarState} {v : VarState}
    (found : vars.find? (·.name == v.name) = some v) : setVar.go v vars = vars := by
  induction vars with
  | nil => simp at found
  | cons w rest ih =>
    rw [List.find?_cons] at found
    split at found
    · cases found
      simp [setVar.go]
    · rename_i different
      simp [setVar.go, different, ih found]

/-- Updating the elements of a complete list keeps its local's type and
initialization. -/
theorem ScalarCell.replaceList {v : VarState} {u : Ty} {es ws : Storage Value} {cap cap' : Nat}
    (old : ScalarCell v (.list es cap)) (ty : v.ty = .list u) (elem : u = .int ∨ u = .bool)
    (counted : ws.Counted) (typed : ∀ w ∈ ws.toList, ScalarValue u w) : ScalarCell v (.list ws cap') := by
  have complete : LocalValue v.ty (.list ws cap') := ty.symm ▸ LocalValue.list elem counted typed
  exact .filled old.access complete (Bool.eq_false_iff.mpr fun h => by cases old.empty h)

/-- A writable binding shares its cell with no other variable that is
no reference. Replacing the list preserves the frame. -/
theorem ScalarFrame.writeSame {prog : Program} {store : Array Value} {vars : List VarState} {env : Env}
    {v : VarState} {loc cap : Nat} {conv : Option Conv} {ws : Storage Value} (frame : ScalarFrame prog store vars env)
    (found : vars.find? (·.name == v.name) = some v) (lookup : env.lookup v.name = some (varBinding loc v conv))
    (writable : v.access ≠ .readOnly) (cell : ScalarCell v (.list ws cap)) :
    ScalarFrame prog (store.set! loc (.list ws cap)) vars env :=
  setVar_found_self found ▸ frame.writeVar (List.mem_of_find?_eq_some found) rfl rfl rfl
    writable lookup cell

end MojoGrimoire.Soundness
