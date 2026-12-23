import MojoGrimoire.Interp.PointerTarget
import MojoGrimoire.Interp.String
import MojoGrimoire.Check.PointerMethods

/-!
What a pointer's methods do (#1822). A pointer holds the location of its
target, or its address, when it was made of a number (#1903).
-/

namespace MojoGrimoire.Interp

open MojoGrimoire.Core MojoGrimoire.Check

/-- Runs the method `m` of a pointer to `target`, a value of type `t`, with
the arguments `vs`. -/
def pointerRun (t : Ty) (target : PointerTarget) (m : Name) (vs : List Value) (destroy : Value → EvalM Unit) :
    EvalM Result := do
  let moved (k : Int) : EvalM Result := do pure (.value (.pointer (← target.offset t k)))
  match m, vs with
  | "__getitem__", [] => do pure (.ref (← pointee t target))
  | "$offset", [k] => do pure (.ref (← pointee t (← target.offset t (← asInt k))))
  | "$span", [n] => do
    let n := (← asInt n).toNat
    -- A view of nothing needs no memory, wherever it starts.
    if n == 0 then return .ref (← alloc (.view (← alloc (.list .empty 0)) 0 0))
    let r ← pointee t target
    let .elem i :: above := r.path.reverse
      | throw (.outside "a view of a value that is no element of a list or an array")
    pure (.ref (← alloc (.view { r with path := above.reverse } i n)))
  | "$size", [] => do pure (.value (.int (← strideOf t)))
  | "$align", [] => do
    let some n := (← get).book.alignment t
      | throw (.outside s!"the alignment of a value of type {Print.tyText t}")
    pure (.value (.int n))
  | "$address", [] => do pure (.value (.int (wrap (← target.number t))))
  | "unsafe_offset", [k] | "__add__", [k] => do moved (← asInt k)
  | "__sub__", [.pointer other] | "offset_from", [.pointer other] => do pure (.value (.int (← other.distance t target)))
  | "unsafe_write", [v] | "unsafe_store", [v] => do
    writeRef (← pointee t target (vacant := true)) v
    pure (.value .none)
  | "unsafe_take_pointee", [] => do pure (.value (← take (← pointee t target)))
  | "unsafe_load", [] => do pure (.value (← readRef (← pointee t target)))
  | "unsafe_deinit_pointee", [] => do
    destroyRef (← pointee t target) destroy
    pure (.value .none)
  | "unsafe_mut_cast", [] => pure (.value (.pointer target))
  | "unsafe_bitcast", [] | "unsafe_origin_cast", [] => do
    pure (.value (.pointer (.address (addressWord (← target.number t)))))
  | "as_imm", [] | "copy", [] => pure (.value (.pointer target))
  | m, [.pointer other] => do
    let some op := BinOp.ofMethod m | stuck s!"unknown method {m} of a pointer"
    binary op (.int (← target.order t other)) (.int 0) >>= fun v => pure (.value v)
  | _, _ => stuck s!"unknown method {m} of a pointer"

/-- Calls the method `m` of the pointer to `target`, of type `t`, with the
arguments that `load` gives for its parameters. -/
def pointerCall (t : Option Ty) (target : PointerTarget) (m : Name) (args : List Expr)
    (load : List Param → List Expr → EvalM (List Arg)) (destroy : Value → EvalM Unit) : EvalM Result := do
  let some (.listIter u k) := t | stuck "a pointer with no pointer type"
  let some sig := pointerMethod u k m args.length | stuck s!"unknown method {m} of a pointer"
  pointerRun u target m (← (← load sig.params args).mapM (·.read)) destroy

end MojoGrimoire.Interp
