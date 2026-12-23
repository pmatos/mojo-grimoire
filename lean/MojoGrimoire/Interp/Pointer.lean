import MojoGrimoire.Interp.String
import MojoGrimoire.Check.PointerMethods

/-!
What a pointer's methods do (#1822). A pointer holds the location of its
target. An offset leads from an element of a list or an array to another
one of the same list. The model gives a value to no pointer past the last
element, or beside a value that is no element.
-/

namespace MojoGrimoire.Interp

open MojoGrimoire.Core MojoGrimoire.Check

/-- The location of the target of a pointer to a value of type `t`. -/
def pointee (_ : Ty) : PointerTarget → EvalM Ref
  | .place r => pure r

/-- The target `k` values after `target`, each of type `t`. -/
def PointerTarget.offset (_ : Ty) (target : PointerTarget) (k : Int) : EvalM PointerTarget :=
  match target with
  | .place r =>
    if k == 0 then pure target else
    match r.path.reverse with
    | .elem i :: above =>
      if 0 ≤ i + k then pure (.place { r with path := above.reverse ++ [.elem (i + k).toNat] })
      else throw (.outside "a pointer before the first element")
    | _ => throw (.outside "a pointer moved from a value that is no element")

/-- How many values, each of type `t`, `b` lies after `a`. -/
def PointerTarget.distance (_ : Ty) : PointerTarget → PointerTarget → EvalM Int
  | .place a, .place b =>
    if a == b then pure 0 else
    match a.path.reverse, b.path.reverse with
    | .elem i :: above, .elem j :: below =>
      if a.loc == b.loc && above == below then pure (j - i)
      else throw (.outside "the distance between values of two owners")
    | _, _ => throw (.outside "the distance between values of two owners")

/-- Runs the method `m` of a pointer to `target`, a value of type `t`, with
the arguments `vs`. -/
def pointerRun (t : Ty) (target : PointerTarget) (m : Name) (vs : List Value) : EvalM Result := do
  let moved (k : Int) : EvalM Result := do pure (.value (.pointer (← target.offset t k)))
  match m, vs with
  | "__getitem__", [] => do pure (.ref (← pointee t target))
  | "$offset", [k] => do pure (.ref (← pointee t (← target.offset t (← asInt k))))
  | "unsafe_offset", [k] | "__add__", [k] => do moved (← asInt k)
  | "__sub__", [.pointer other] => do pure (.value (.int (← other.distance t target)))
  | "as_imm", [] | "copy", [] => pure (.value (.pointer target))
  | "__eq__", [.pointer other] => pure (.value (.bool (target == other)))
  | "__ne__", [.pointer other] => pure (.value (.bool (target != other)))
  | m, [.pointer other] => do
    let some op := BinOp.ofMethod m | stuck s!"unknown method {m} of a pointer"
    binary op (.int (← other.distance t target)) (.int 0) >>= fun v => pure (.value v)
  | _, _ => stuck s!"unknown method {m} of a pointer"

/-- Calls the method `m` of the pointer to `target`, of type `t`, with the
arguments that `load` gives for its parameters. -/
def pointerCall (t : Option Ty) (target : PointerTarget) (m : Name) (args : List Expr)
    (load : List Param → List Expr → EvalM (List Arg)) : EvalM Result := do
  let some (.listIter u k) := t | stuck "a pointer with no pointer type"
  let some sig := pointerMethod u k m args.length | stuck s!"unknown method {m} of a pointer"
  pointerRun u target m (← (← load sig.params args).mapM (·.read))

end MojoGrimoire.Interp
