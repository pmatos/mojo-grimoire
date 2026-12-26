import MojoGrimoire.Interp.Range
import MojoGrimoire.Interp.Slices
import MojoGrimoire.Interp.View

/-!
What gives a view and what a view's methods do (#1225). The bounds of a
contiguous slice are checked when the slice runs, and are never adjusted: a
bound that is negative or past the end fails, and so does a start past the
end of the slice.
-/

namespace MojoGrimoire.Interp

open MojoGrimoire.Core MojoGrimoire.Check

/-- The view that the contiguous slice `s`, whose written parts have the
values `vs`, gives of the `length` elements from `first` of the value at
`origin`. -/
def viewSlice (s : Slice) (origin : Ref) (first length : Nat) (vs : List Value) : EvalM Value := do
  let start :: stop :: _ ← sliceValues s.parts vs | stuck "a slice without bounds"
  let a := start.getD 0
  let b := stop.getD length
  unless 0 ≤ a && a ≤ b && b ≤ length do fail .indexOutOfBounds
  pure (.view origin (first + a.toNat) (b - a).toNat)

/-- Puts the copies that `copy` makes of `vs`, one after the other, into the
elements of the view from `first` of the value at `origin`. Each element is
destroyed with `drop` before the copy that takes its place is made. -/
def viewStore (drop : Value → EvalM Unit) (copy : Value → EvalM Value) (origin : Ref)
    (first : Nat) (vs : List Value) : EvalM Unit := do
  for (v, i) in vs.zipIdx do
    let r ← viewElem origin first vs.length i
    drop (← readRef r)
    writeRef r (← copy v).narrow

/-- Runs the method `m` of the view of the `length` elements from `first`
of the value at `origin`, with its arguments `sides`. A copy is
a view of its own. A traversal reads the length once, before its first
element. Two views of the same number of elements are compared element by
element with `differ`, up to the first that differs, unless both show the
same elements, and a search compares
each with its argument by `equal`. A swap raises an error for an index greater than the
length, unless it is `unsafe_swap_elements`. A copy from a view of another length, and
any other swap outside the view, reach memory that the view does not show. -/
def viewMethodRun (equal differ : Side → Side → EvalM Bool) (drop : Value → EvalM Unit)
    (copy : Value → EvalM Value) (origin : Ref) (first length : Nat) (m : Name)
    (sides : List Side) : EvalM Result := do
  let vs := sides.map (·.2)
  let own : EvalM (List Side) := shownSides (none, .view origin first length)
  let isEqual (other : Side) : EvalM Bool := do
    let (xs, ys) := (← own, ← shownSides other)
    if xs.length != ys.length then pure false
    else if xs.all (·.1.isSome) && xs.map (·.1) == ys.map (·.1) then pure true
    else (xs.zip ys).allM fun (x, y) => differ x y
  if let [other] := sides then
    match viewMethodName m with
    | "__eq__" => return .value (.bool (← isEqual other))
    | "__ne__" => return .value (.bool !(← isEqual other))
    | "__contains__" =>
      let target := (other.1, other.2.narrow)
      return .value (.bool (← (← own).anyM fun x => equal x target))
    | "copy_from" =>
      let ys ← shownSides other
      unless ys.length == length do throw (.outside "a copy from a view of another length")
      viewStore drop copy origin first (ys.map (·.2))
      return .value .none
    | _ => pure ()
  match m, vs with
  | "fill", [v] => do
    viewStore drop copy origin first (List.replicate length v)
    pure (.value .none)
  | "reverse", [] => do
    viewStore (fun _ => pure ()) pure origin first (← viewElems origin first length).reverse
    pure (.value .none)
  | "swap_elements", [a, b] | "unsafe_swap_elements", [a, b] => do
    let (i, j) := (← asInt a, ← asInt b)
    if m == "swap_elements" && (i > length || j > length) then
      throw (raiseText s!"index out of bounds (length: {length}, a: {i}, b: {j})")
    unless 0 ≤ i && i < length && 0 ≤ j && j < length do
      throw (.outside "a swap of elements outside a view")
    let (x, y) := (← viewElem origin first length i, ← viewElem origin first length j)
    let (v, w) := (← readRef x, ← readRef y)
    writeRef x w
    writeRef y v
    pure (.value .none)
  | "__iter__", [] | "$moveIterator", [] | "copy", [] | "$reading", [] | "$walked", [] =>
    pure (.ref (← alloc (.view origin first length)))
  | "$positions", [] => pure (.value (rangeValue .zero ⟨0, length, 1⟩))
  | "$element", [k] => do pure (.ref (← viewElem origin first length (← asInt k)))
  | "__len__", [] => pure (.value (.int length))
  | "__bool__", [] => pure (.value (.bool (length != 0)))
  | _, _ => match sliceOf m with
    | some s => do pure (.ref (← alloc (← viewSlice s origin first length vs)))
    | none => stuck s!"unknown method {m} of a view"

end MojoGrimoire.Interp
