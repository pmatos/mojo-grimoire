import MojoGrimoire.Interp.Address

/-!
What a pointer points to, as a place and as an address (#1822, #1903). An
offset leads from an element of a list or an array to another one of the same
list. From any other place it leads to an address, and so does one before the
first element.
-/

namespace MojoGrimoire.Interp

open MojoGrimoire.Core MojoGrimoire.Check

/-- The address that a machine word holds for `n`. -/
def addressWord (n : Int) : Nat := (n % 2 ^ 64).toNat

/-- The location of the target of a pointer to a value of type `t`. -/
def pointee (t : Ty) (target : PointerTarget) (vacant := false) : EvalM Ref := do
  match target with
  | .place r =>
    if let some v := (← get).store[r.loc]? then
      if (v.get r.path).isNone then noValue (← addressOf t r) "no value"
    pure r
  | .address n => placeAt t n vacant

/-- The address of the target of a pointer to a value of type `t`. -/
def PointerTarget.number (t : Ty) : PointerTarget → EvalM Int
  | .place r => do pure (← addressOf t r)
  | .address n => pure n

/-- The target `k` values after `target`, each of type `t`. -/
def PointerTarget.offset (t : Ty) (target : PointerTarget) (k : Int) : EvalM PointerTarget := do
  if k == 0 then return target
  if let .place r := target then
    if let .elem i :: above := r.path.reverse then
      if 0 ≤ i + k then return .place { r with path := above.reverse ++ [.elem (i + k).toNat] }
  pure (.address (addressWord ((← target.number t) + k * (← strideOf t))))

/-- How many values, each of type `t`, `b` lies after `a`. -/
def PointerTarget.distance (t : Ty) (a b : PointerTarget) : EvalM Int := do
  if a == b then return 0
  if let (.place a, .place b) := (a, b) then
    if let (.elem i :: above, .elem j :: below) := (a.path.reverse, b.path.reverse) then
      if a.loc == b.loc && above == below then return j - i
  let size ← strideOf t
  if size == 0 then return 0
  pure (Int.tdiv ((← b.number t) - (← a.number t)) size)

/-- Whether `a` lies before `b`, both pointers to values of type `t`, and
whether they are the same place. -/
def PointerTarget.order (t : Ty) (a b : PointerTarget) : EvalM Int := do
  if a == b then return 0
  if a matches .place _ && b matches .place _ then return ← b.distance t a
  pure ((← a.number t) - (← b.number t))

end MojoGrimoire.Interp
