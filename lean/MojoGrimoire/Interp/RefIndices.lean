import MojoGrimoire.Interp.Range
import MojoGrimoire.Interp.Unwind
import MojoGrimoire.Check.FnTypes

/-!
The indices of a subscript read late passed `mut` that its setter takes
`mut` (#1582). One that names a place is passed to the getter, and so to
the setter, as a reference into that place, so that what the setter
changes there changes the place. `MojoGrimoire.Interp.Prepare` uses them.
-/

namespace MojoGrimoire.Interp

open MojoGrimoire.Core MojoGrimoire.Check

mutual
/-- Whether the index `e` of a getter is a place with no temporary in it, or
the call of a late getter that returns a reference and takes only such
indices (`refGetter`): what a setter that takes it `mut` changes there
changes that place (`byRefIndices`, #1582). -/
def plainIndex (prog : Program) : Expr → Bool
  | .place (.var _) | .place (.field (.var _) _) => true
  | .place (.index (.var _) (.int _)) | .place (.index (.var _) (.place (.var _))) => true
  | .withDrops e@(.call _ _) _ _ _ => plainIndex prog e
  | e@(.call _ (r :: args)) => refGetter prog e && plainIndex prog r && plainIndices prog args
  | _ => false

/-- Whether every index of `es` is a `plainIndex`. -/
def plainIndices (prog : Program) : List Expr → Bool
  | [] => true
  | e :: es => plainIndex prog e && plainIndices prog es
end

/-- The pending index `a` of a getter, prepared as the getter takes it, as
a reference: a place, or a reference that a getter returns, read by value
for the getter. -/
def byRef : Pending → Pending
  | .load (.loc r) => .arg (.place r)
  | .load o@(.getter ..) => .temp o
  | a => a

/-- The pending indices `as` of a getter, written `es`, each one that the
setter takes `mut`, for `prms`, and that is a `plainIndex`, passed as a
reference (`byRef`). -/
def refIndices (prog : Program) : List Param → List Expr → List Pending → List Pending
  | p :: ps, e :: es, a :: as =>
    (if p.conv == .mutable && plainIndex prog e then byRef a else a) :: refIndices prog ps es as
  | _, _, as => as

/-- The getter `o` of a subscript read late passed `mut`, written with the
receiver and indices `es`, whose setter `set` stores it back: an index
that the setter takes `mut` is passed to the getter, and so to the
setter, as a reference into the place it names, so that what the setter
changes there changes the place, as Mojo does (#1582). An index that
makes a temporary is passed by value, and what the setter changes there is
seen nowhere else. -/
def byRefIndices (prog : Program) : Option FunDecl → List Expr → Operand → Operand
  | some set, _ :: es, .getter fd (r :: as) pre early post =>
    .getter fd (r :: refIndices prog set.params.tail es as) pre early post
  | _, _, o => o

/-- Locate an element, retaining its reference when it has one.
A nested access through a range getter, such as `r[i][0]`, uses
the computed integer directly. A sum of literals is an `Int` there. -/
def indexedRef (base : Result) (k : Int) : EvalM Result := do
  let v ← base.read (elements := false)
  match v with
  | .list es _ =>
    let .ref r := base | stuck "expected a sequence location"
    let j ← position es.length k
    pure (.ref { r with path := r.path ++ [.elem j] })
  | .view origin first length => do pure (.ref (← viewElem origin first length k))
  | .int _ | .num _ => do let _ ← position 1 k; pure base
  | .intLit n => do let _ ← position 1 k; pure (.value (.int (wrap n)))
  | .struct s fs =>
    if isGather s then return .ref (← gatheredElem fs k)
    let some t := rangeType? (.struct s) | stuck "expected a range"
    pure (.value (← rangeIndex t fs k))
  | _ => stuck "index into a value that is not a sequence"

end MojoGrimoire.Interp
