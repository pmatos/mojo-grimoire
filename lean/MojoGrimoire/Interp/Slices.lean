import MojoGrimoire.Interp.Args
import MojoGrimoire.Core.Slice

/-!
A strided slice of a list (#1225): a new list of copies of the elements
at the positions that the standard library's `Slice.indices` gives, in
that order. It reads the list's length once its parts are evaluated.
-/

namespace MojoGrimoire.Interp

open MojoGrimoire.Core

/-- The bound `s` of a slice of a list of `len` elements with the step
`step`, as `Slice.indices` adjusts it: a negative one counts from the end,
and one outside the list is moved to the end of it that the step's
direction stops at. -/
def sliceBound (len step s : Int) : Int :=
  if s < 0 then
    if s + len < 0 then (if 0 < step then 0 else -1) else s + len
  else if len ≤ s then (if 0 < step then len else len - 1)
  else s

/-- The positions that the slice `start:stop:step` of a list of `len`
elements takes, in order. An omitted bound is the end of the list that the
step's direction starts from or stops at. A step of 0 takes none. -/
def slicePositions (len : Nat) (start stop : Option Int) (step : Int) : List Nat :=
  let n : Int := len
  let first := start.elim (if 0 < step then 0 else n - 1) (sliceBound n step)
  let last := stop.elim (if 0 < step then n else -1) (sliceBound n step)
  let r : IntRange := ⟨first, last, step⟩
  Fin.foldr r.length (fun i positions => (r.get i).toNat :: positions) []

/-- The values of the parts `ps` of a slice, given those `vs` of the
written ones, in order. A part that is not written, or whose value is
`None` or an empty optional value, is omitted. -/
def sliceValues : List SlicePart → List Value → EvalM (List (Option Int))
  | [], [] => pure []
  | [], _ => stuck "a slice with more values than parts"
  | .absent :: ps, vs => do pure (none :: (← sliceValues ps vs))
  | _ :: ps, v :: vs => do
    let k ← match v with
      | .none => pure none
      | .struct _ [(_, .list held _)] => held.toList.head?.mapM asInt
      | v => some <$> asInt v
    pure (k :: (← sliceValues ps vs))
  | _ :: _, [] => stuck "a slice with fewer values than parts"

/-- What the strided slice `s` of the list `es` gives, its written parts
having the values `vs`. An omitted step is 1. -/
def stridedSlice (s : Slice) (es : Storage Value) (vs : List Value) : EvalM Value := do
  let [start, stop, step] ← sliceValues s.parts vs | stuck "a slice with other parts"
  let copies ← (slicePositions es.length start stop (step.getD 1)).mapM fun k => do
    let some e := es[k]? | stuck "a slice out of range"
    readValue e
  pure (.packed copies)

end MojoGrimoire.Interp
