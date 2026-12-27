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

mutual
/-- The pending index `a` of a getter, written `e`, that its setter takes `mut`: a `plainIndex` is
passed as a reference (`byRef`), and a subscript that is read late itself, and gives a value, is kept
with its own setter, which stores back what the outer setter changes in it (`Pending.mutLate`). -/
def changedIndex (prog : Program) : Expr → Pending → Pending
  | .withDrops e _ _ _, a => changedIndex prog e a
  | .call f (q :: es), .load (.getter fd (r :: as) pre early post) =>
    if plainIndex prog (.call f (q :: es)) then byRef (.load (.getter fd (r :: as) pre early post)) else
    match if refGetter prog (.call f (q :: es)) then none else lateSetter prog f with
    | some set => .mutLate (.getter fd (r :: refIndices prog set.params.tail es as) pre early post) (some set)
    | none => .load (.getter fd (r :: as) pre early post)
  | e, a => if plainIndex prog e then byRef a else a

/-- The pending indices `as` of a getter, written `es`, each one that the
setter takes `mut`, for `prms`, as `changedIndex` says. -/
def refIndices (prog : Program) : List Param → List Expr → List Pending → List Pending
  | p :: ps, e :: es, a :: as =>
    (if p.conv == .mutable then changedIndex prog e a else a) :: refIndices prog ps es as
  | _, _, as => as
end

/-- The getter `o` of a subscript read late passed `mut`, written with the
receiver and indices `es`, whose setter `set` stores it back: an index
that the setter takes `mut` is passed to the getter, and so to the
setter, as a reference into the place it names, so that what the setter
changes there changes the place, as Mojo does (#1582). An index that is a subscript with a
setter of its own is stored back by it (`changedIndex`). Any other index that
makes a temporary is passed by value, and what the setter changes there is
seen nowhere else. -/
def byRefIndices (prog : Program) : Option FunDecl → List Expr → Operand → Operand
  | some set, _ :: es, .getter fd (r :: as) pre early post =>
    .getter fd (r :: refIndices prog set.params.tail es as) pre early post
  | _, _, o => o

mutual
/-- The operand `o` with each index that is kept with its setter (`changedIndex`) only read, at any
depth: a getter that takes it by value stores nothing back. -/
def readIndices : Operand → Operand
  | .getter fd args pre early post => .getter fd (readArgs fd.params args) pre early post
  | o => o

/-- The arguments `args` of a getter, for its parameters `prms`, as `readIndices` says. -/
def readArgs : List Param → List Pending → List Pending
  | p :: ps, a :: as => (match a with
    | .mutLate o set => if p.conv == .mutable then .mutLate o set else .load (readIndices o)
    | a => a) :: readArgs ps as
  | _, as => as
end

/-- The arguments of the setter `set` that stores back the temporary `r` of a subscript read late, from
those of its getter, `args`: the receiver as a place, and what a `var` parameter takes as a value that moves
out of the temporary that the getter read (#1582). -/
def setterArgs (set : FunDecl) (args : List Pending) (r : Ref) : EvalM (List Pending) := do
  let args := match args with
    | .load (.loc q) :: rest => .arg (.place q) :: rest
    | args => args
  (args ++ [.arg (.temp r)]).zipIdx.mapM fun (a, i) =>
    if i == 0 || !(set.params[i]?).any (·.conv == .owned) then pure a else match a with
    | .arg (.temp q) => do pure (.arg (.value (← take q)))
    | .temp o => pure (.load o)
    | a => pure a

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
