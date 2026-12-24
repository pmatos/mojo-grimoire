import MojoGrimoire.Interp.PointerTarget
import MojoGrimoire.Interp.String
import MojoGrimoire.Interp.VectorCalls
import MojoGrimoire.Check.PointerMethods

/-!
What a pointer's methods do (#1822). A pointer holds the location of its
target, or its address, when it was made of a number (#1903).
-/

namespace MojoGrimoire.Interp

open MojoGrimoire.Core MojoGrimoire.Check

/-- The first of `n` new places for values of the type `t`, each of which holds
`blank`: no value yet, or the fields of a struct without theirs. -/
def newMemory (t : Ty) (n : Int) (blank : Value) : EvalM Ref := do
  let n := n.toNat
  let r ← allocAs (.array t n) (.list ((Storage.empty : Storage Value).pushMany n blank) n)
  pure { r with path := [.elem 0] }

/-- Gives back the memory that `r` is in. A value left there is not
destroyed, and no place is there any more. -/
def freeMemory (r : Ref) : EvalM Unit := writeRef ⟨r.loc, []⟩ (.list .empty 0)

/-- What the methods of a pointer do with a value: `destroy` destroys one, `move`
gives what moving it gives, and `blank` is a value of a type that is still to be
built. -/
structure ValueSteps where
  destroy : Value → EvalM Unit
  move : Value → EvalM Value
  blank : Ty → EvalM Value

/-- Runs the method `m` of a pointer to `target`, a value of type `t`, with
the arguments `vs`. A value that `unsafe_write` puts into memory moves there, and
moves again when `unsafe_take_pointee` takes it out. -/
def pointerRun (t : Ty) (target : PointerTarget) (m : Name) (vs : List Value) (steps : ValueSteps) :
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
  | "$new", [k] => do pure (.value (.pointer (.place (← newMemory t (← asInt k) (← steps.blank t)))))
  | "$held", [] => pure (.value (.pointer target))
  | "$free", [] => do
    freeMemory (← match target with
      -- Memory for nothing has no place.
      | .place ⟨loc, [.elem 0]⟩ => do
        if (← get).book.arrays[loc]? matches some (.array _ 0) then pure ⟨loc, []⟩ else pointee t target (vacant := true)
      | _ => pointee t target (vacant := true))
    pure (.value .none)
  | "$address", [] => do pure (.value (.int (wrap (← target.number t))))
  | "unsafe_offset", [k] | "__add__", [k] => do moved (← asInt k)
  | "__sub__", [.pointer other] | "offset_from", [.pointer other] => do pure (.value (.int (← other.distance t target)))
  | "unsafe_write", [v] => do
    let r ← pointee t target (vacant := true)
    writeRef r (← steps.move v)
    pure (.value .none)
  | "unsafe_store", [v] | "$write", [v] => do
    writeRef (← pointee t target (vacant := true)) v
    pure (.value .none)
  | "unsafe_take_pointee", [] => do pure (.value (← steps.move (← take (← pointee t target))))
  | "unsafe_load", [] => do pure (.value (← readRef (← pointee t target)))
  | "unsafe_deinit_pointee", [] => do
    destroyRef (← pointee t target) steps.destroy
    pure (.value .none)
  | "unsafe_mut_cast", [] => pure (.value (.pointer target))
  | "unsafe_bitcast", [] | "unsafe_origin_cast", [] => do
    pure (.value (.pointer (.address (addressWord (← target.number t)))))
  | "as_imm", [] | "copy", [] => pure (.value (.pointer target))
  | m, args => match laneMove? m, args with
  | some ("unsafe_load", v), [] => do
    let xs ← (List.range v.length).mapM fun (i : Nat) => do readRef (← pointee t (← target.offset t (i : Nat)))
    pure (.value (.ofLanes v xs))
  | some ("unsafe_store", _), [v] => do
    let some xs := v.lanes? | stuck "a store of what is no vector"
    for (x, i) in xs.zipIdx do writeRef (← pointee t (← target.offset t i) (vacant := true)) x
    pure (.value .none)
  | _, [.pointer other] => do
    let some op := BinOp.ofMethod m | stuck s!"unknown method {m} of a pointer"
    binary op (.int (← target.order t other)) (.int 0) >>= fun v => pure (.value v)
  | _, _ => stuck s!"unknown method {m} of a pointer"

/-- The name of the struct that holds the bytes of a text to which a pointer of
a view leads, and of its field. The bytes have no address here, since a view
does not tell where in its text it starts (#1820). -/
def shownBytesName : Name := "$shownBytes"

/-- The pointer that the method `m` of the value at `r`, of the type `t`, gives,
when that is a view of a text or a `StaticString`: one to the first of the bytes
that it shows, in a place of their own. A byte 0 follows those of a
`StaticString`. -/
def shownPointer (t : Option Ty) (m : Name) (r : Ref) : EvalM (Option Value) := do
  if m != "unsafe_ptr" || !t.any fun t => t == staticText || isTextSpan t then return none
  let (text, last) ← match ← readRef r with
    | .string s => pure (s, ([] : List Nat))
    | .struct _ [(_, .string s)] => pure (s, [0])
    | _ => stuck "a view of a text that shows none"
  let bytes := (text.toUTF8.toList.map (·.toNat) ++ last).map fun (b : Nat) => Value.num (.ofInt (.int .uint8) b)
  let held ← alloc (.struct shownBytesName [(shownBytesName, .list (.ofList bytes) bytes.length)])
  pure (some (.pointer (.place { held with path := held.path ++ [.field shownBytesName, .elem 0] })))

/-- Calls the method `m` of the pointer to `target`, of type `t`, with the
arguments that `load` gives for its parameters. -/
def pointerCall (t : Option Ty) (target : PointerTarget) (m : Name) (args : List Expr)
    (load : List Param → List Expr → EvalM (List Arg)) (steps : ValueSteps) : EvalM Result := do
  let some (.listIter u k) := t | stuck "a pointer with no pointer type"
  let some sig := pointerMethod u k m args.length | stuck s!"unknown method {m} of a pointer"
  pointerRun u target m (← (← load sig.params args).mapM (·.read)) steps

end MojoGrimoire.Interp
