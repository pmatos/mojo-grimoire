import MojoGrimoire.Soundness.ListIndex
import MojoGrimoire.Soundness.ScalarLocals

/-! Replacing a scalar list cell, appending, popping and storing
at a fixed index update one list root and preserve the other cells. A variable whose cell
holds a list is owned, so no other variable that is no reference shares
the root. An `Int` literal is stored as an `Int`. -/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- Reading a complete scalar changes nothing. -/
theorem readScalarValue {m : Machine} {u : Ty} {v : Value} (scalar : ScalarValue u v) :
    ReadOnly (readValue v) m v := by
  cases scalar <;> exact ReadOnly.pure _ _

/-- A scalar `Int`, from a variable or a literal, is read as an integer. -/
theorem ScalarValue.asInt {v : Value} (h : ScalarValue .int v) : ∃ k, asInt v = pure k := by
  cases h <;> exact ⟨_, rfl⟩

/-- Appending to a list rewrites just its root and gives `None`. -/
theorem appendRoot {m : Machine} {loc : Nat} {es : List Value} (slot : m.store[loc]? = some (.list es))
    (v : Value) : Executes (listMethodOn ⟨loc, []⟩ "append" [v]) m
      (fun r store => r = .value .none ∧ store = m.store.set! loc (.list (es ++ [v.narrow]))) := by
  unfold listMethodOn
  refine (readListRoot slot).bindExec ?_
  exact (writeRoot slot (.list (es ++ [v.narrow]))).bind fun _ _ stored => Executes.pure ⟨rfl, stored⟩

/-- Popping the last element yields its scalar and rewrites just the list
root. If the list is empty, the operation stops out of bounds. -/
theorem popLastRoot {m : Machine} {loc : Nat} {es : List Value} {u : Ty}
    (slot : m.store[loc]? = some (.list es)) (typed : ∀ w ∈ es, ScalarValue u w) :
    Executes (listMethodOn ⟨loc, []⟩ "pop" []) m
      (fun r store => Returns u r ∧ store = m.store.set! loc (.list es.dropLast)) := by
  unfold listMethodOn
  refine (readListRoot slot).bindExec ?_
  dsimp only
  cases last : es.getLast? with
  | none => exact Executes.outOfBounds _ _
  | some v =>
    have scalar := typed v (List.mem_of_getLast? last)
    apply (readScalarValue scalar).bindExec
    exact (writeRoot slot (.list es.dropLast)).bind fun _ _ stored =>
      Executes.pure ⟨⟨v, rfl, scalar.valueOf⟩, stored⟩

/-- Popping at an integer index yields the scalar at that index and
rewrites just the list root. An out-of-bounds index ends the run there. -/
theorem popIndexRoot {m : Machine} {loc : Nat} {es : List Value} {u : Ty}
    (slot : m.store[loc]? = some (.list es)) (typed : ∀ w ∈ es, ScalarValue u w) (k : Value)
    (index : ScalarValue .int k) :
    Executes (listMethodOn ⟨loc, []⟩ "pop" [k]) m
      (fun r store => Returns u r ∧ ∃ j, j < es.length ∧ store = m.store.set! loc (.list (es.eraseIdx j))) := by
  obtain ⟨i, asI⟩ := index.asInt
  unfold listMethodOn
  refine (readListRoot slot).bindExec ?_
  simp only [asI, pure_bind]
  refine (positionRuns es.length i m).bind fun j state ⟨lt, same⟩ => ?_
  have get : es[j]? = some es[j] := List.getElem?_eq_getElem lt
  simp only [get]
  have scalar := typed es[j] (List.getElem_mem lt)
  apply (readScalarValue scalar).bindExec
  exact (writeRoot (same.symm ▸ slot) (.list (es.eraseIdx j))).bind fun _ _ stored =>
    Executes.pure ⟨⟨es[j], rfl, scalar.valueOf⟩, j, lt, stored.trans (by rw [same])⟩

/-- Assigning an in-bounds scalar element stores a list with the element
replaced, leaving the other cells unchanged. -/
theorem writeListElem {m : Machine} {loc : Nat} {es : List Value} {j : Nat}
    (slot : m.store[loc]? = some (.list es)) (lt : j < es.length) (w : Value) :
    Executes (writeRef ⟨loc, [.elem j]⟩ w) m (fun _ store => store = m.store.set! loc (.list (es.set j w))) := by
  intro depth
  have state : (get : EvalM Machine) {m with depth} = (.ok {m with depth}, {m with depth}) := rfl
  simp [writeRef, bind, ExceptT.bind, StateT.bind, state, ExceptT.bindCont, slot, Value.set, lt]
  exact ⟨rfl, rfl⟩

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
theorem ScalarCell.replaceList {v : VarState} {u : Ty} {es ws : List Value}
    (old : ScalarCell v (.list es)) (ty : v.ty = .list u) (elem : u = .int ∨ u = .bool)
    (typed : ∀ w ∈ ws, ScalarValue u w) : ScalarCell v (.list ws) := by
  have complete : LocalValue v.ty (.list ws) := ty.symm ▸ LocalValue.list elem typed
  refine ⟨old.access, old.ty, .inr complete, fun _ => complete, fun empty => ?_, fun borrowed => ?_⟩
  · cases old.empty empty
  · have scalar := old.borrowed borrowed
    rw [ty] at scalar
    cases scalar

/-- A variable whose cell holds a list is owned: the cell of a variable the
function does not own holds a scalar. -/
theorem ScalarCell.list_owned {v : VarState} {es : List Value} (cell : ScalarCell v (.list es)) :
    v.access = .owned :=
  Classical.byContradiction fun free => by
    have scalar := cell.borrowed free
    generalize v.ty = t at scalar
    cases scalar

/-- Writing a list into an existing variable's cell with a value that
satisfies its current typing does not change the variables of the frame:
the variable is owned, so no other variable that is no reference shares
its cell. -/
theorem ScalarFrame.writeSame {prog : Program} {store : Array Value} {vars : List VarState} {env : Env}
    {v : VarState} {loc : Nat} {ws : List Value} (frame : ScalarFrame prog store vars env)
    (found : vars.find? (·.name == v.name) = some v) (lookup : env.lookup v.name = some (varBinding loc v))
    (cell : ScalarCell v (.list ws)) : ScalarFrame prog (store.set! loc (.list ws)) vars env :=
  setVar_found_self found ▸ frame.writeVar (List.mem_of_find?_eq_some found) rfl rfl rfl
    (by rw [cell.list_owned]; nofun) lookup cell

end MojoGrimoire.Soundness
