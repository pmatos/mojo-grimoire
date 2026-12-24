import MojoGrimoire.Interp.Machine

/-!
Views of consecutive elements (#1225). A view holds the location of its list
or array, the position of its first element and its length, and none of the
elements: reading one reads it where it lies.
-/

namespace MojoGrimoire.Interp

open MojoGrimoire.Core

/-- An operand of an equality: its value, and the place that it is read
from, when it is one. -/
abbrev Side := Option Ref × Value

/-- The place one `step` below the place `r`, if there is one. -/
def below (r : Option Ref) (step : Step) : Option Ref :=
  r.map fun r => { r with path := r.path ++ [step] }

/-- The location of the element at the index `k` of the view of the
`length` elements from `first` of the value at `origin`. -/
def viewElem (origin : Ref) (first length : Nat) (k : Int) : EvalM Ref := do
  let i ← position length k
  pure { origin with path := origin.path ++ [.elem (first + i)] }

/-- The elements that the view of the `length` elements from `first` of the
value at `origin` shows. Those of a text are its bytes, with the zero byte that
follows them. -/
def viewElems (origin : Ref) (first length : Nat) : EvalM (List Value) := do
  let es ← match ← readRef origin (elements := false) with
    | .list es _ => pure es
    | .string text => pure (.ofList ((text.toUTF8.push 0).toList.map fun b =>
        .num (.int (.ofInt .uint8 b.toNat))))
    | _ => fail .indexOutOfBounds
  let shown := (es.drop first).take length
  if shown.length < length then fail .indexOutOfBounds
  shown.toList.mapM readValue

/-- A view as the list of the elements that it shows, and any other value as
it is. -/
def shownList : Value → EvalM Value
  | .view origin first length => do pure (.packed (← viewElems origin first length))
  | v => pure v

/-- The elements of the operand `s`, a list or a view, each with its place
when it has one. -/
def shownSides (s : Side) : EvalM (List Side) := do
  let (r, first) := match s with
    | (_, .view origin first _) => (some origin, first)
    | (r, _) => (r, 0)
  let .list es _ ← shownList s.2 | stuck "expected a list or a view"
  pure (es.toList.zipIdx.map fun (e, i) => (below r (.elem (first + i)), e))

/-- The argument at the index `k` among those that `fs` holds (`gathered`). An
index out of range stops the run, where the compiler's program reads memory
that is not part of `xs`. -/
def gatheredElem (fs : List (Name × Value)) (k : Int) : EvalM Ref := do
  let some (_, .view r _ _) := fs[← position fs.length k]? | stuck "expected an argument"
  pure r

end MojoGrimoire.Interp
