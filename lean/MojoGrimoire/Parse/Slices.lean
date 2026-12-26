import MojoGrimoire.Core.Tuple
import MojoGrimoire.Core.Quick.Slice

/-!
The reading of a slice `p[a:b:c]` as the call of `p`'s getter
(`MojoGrimoire.Core.Slice`, #1225). The parser records which parts are
written, a literal `None` counting as none, and which bounds are list
literals, and inference records which parts have the type `None`, which chooses the getter. A write to a slice, `p[a:b] = e`, is one to
the place that the call gives, until inference finds what it writes
(`MojoGrimoire.Parse.sliceWrite`).
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- A part of a slice as written: a literal `None` is as if it were not. -/
def writtenPart : Option Expr → Option Expr
  | some (.place (.var "None")) => none
  | e => e

/-- The mark of the start or the end `e` of a slice: a list literal is
recorded as one, so that inference keeps it, where it would take `[k]` for
`k`. -/
def boundMark : Option Expr → SlicePart
  | none => .absent
  | some (.list .unknown _) => .unfit
  | some _ => .given

/-- The call that the slice of `p` with the parts `start`, `stop` and `step`
is, each `none` when it is not written. -/
def sliceCall (p : Place) (start stop step : Option Expr) : Expr :=
  let start := writtenPart start
  let stop := writtenPart stop
  let step := writtenPart step
  .method p (Slice.name ⟨boundMark start, boundMark stop, if step.isSome then .given else .absent⟩)
    ([start, stop, step].filterMap id)

/-- The value `value` that is assigned to a place, where `e` is what is
written: the view of a list that `e` names is its conversion (`convertedSlice`). -/
def convertedView (e value : Expr) : Expr :=
  match e, value with
  | .place _, .method p m [] =>
    if m == Slice.name ⟨.absent, .absent, .absent⟩ then .method p convertedSlice.name [.call noneCall []] else value
  | _, value => value

/-- The callee of the `Slice` that the parts of a written slice make, which
no variable hides. -/
def sliceMaker : Name := "$slice"

/-- A slice that is one of several indices, as the `Slice` that it makes (#2047). -/
def sliceIndex (start stop step : Option Expr) : Expr :=
  .call sliceMaker ([start, stop, step].map (·.getD (.place (.var "None"))))

/-- A slice that is an index given by keyword: a call whose name is the slice's. -/
def keywordSlice (start stop step : Option Expr) : Expr :=
  match sliceCall (.var "") start stop step with
  | .method _ m vs => .call m vs
  | e => e

/-- The marks of the parts `ps` once the written ones have the types `ts`,
in order. A step is an `Int` and an `Optional[Int]` does not fit it, and no
number of another type fits a start or an end. -/
def retypeParts : List SlicePart → List (Option Ty) → List SlicePart
  | [], _ => []
  | .absent :: ps, ts => .absent :: retypeParts ps ts
  | .unfit :: ps, _ :: ts => .unfit :: retypeParts ps ts
  | .optional :: ps, _ :: ts => .optional :: retypeParts ps ts
  | _ :: ps, t :: ts =>
    let part := match t with
      | some .noneType => .noneTyped
      | some (.struct "Optional[Int]") => if ps.isEmpty then .unfit else .optional
      | some (.num k) => if ps.isEmpty || k == .int .int then .given else .unfit
      | _ => .given
    part :: retypeParts ps ts
  | p :: ps, [] => p :: retypeParts ps []

/-- The slice `s` once its written parts have the types `ts`. -/
def retype (s : Slice) (ts : List (Option Ty)) : Slice :=
  match retypeParts s.parts ts with
  | [a, b, c] => ⟨a, b, c⟩
  | _ => s

/-- The name of the method `m` called with arguments of the types `ts`: a
slice's name records which of its parts have the type `None`. -/
def sliceName (m : Name) (ts : Thunk (List (Option Ty))) : Name :=
  match sliceOf m, storeOf m with
  | some s, _ => (retype s ts.get).name
  | _, some s => (retype s ts.get).storeName
  | _, _ => m

end MojoGrimoire.Parse
