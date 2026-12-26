import MojoGrimoire.Interp.Memory
import MojoGrimoire.Interp.String
import MojoGrimoire.Interp.ForeignResult
import MojoGrimoire.Interp.VectorCalls
import MojoGrimoire.Interp.Range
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

/-- What the call `s` of a pointer to `target`, of the type `t`, does with the values `args` (#1822): it reads or
writes one lane after the other, so the last one stays where two have the same place. A lane that the mask leaves
out is not written, and reads as that of `default`, or 0. -/
def spreadLanes (t : Ty) (target : PointerTarget) (s : SpreadMove) (args : List Value) : EvalM Value := do
  let arg (x : Name) : Option Value := (s.given.zip args).lookup x
  let lanesOf (x : Name) : EvalM (List Value) := match (arg x).bind Value.lanes? with
    | some xs => pure xs
    | none => stuck s!"a method that moves lanes without `{x}`"
  let count := s.moved.length
  let offsets ← match arg "stride" with
    | some k => do
      let k ← asInt k
      pure ((List.range count).map fun (i : Nat) => k * i)
    | none => do (← lanesOf "offset").mapM asInteger
  let chosen ← if (arg "mask").isSome then do pure ((← lanesOf "mask").map laneHolds) else pure (List.replicate count true)
  if s.writes then
    for (x, k, taken) in (← lanesOf "val").zip (offsets.zip chosen) do
      if taken then writeRef (← pointee t (← target.offset t k) (vacant := true)) x
    return .none
  let others ← if (arg "default").isSome then lanesOf "default"
    else pure (List.replicate count (.ofNumber (.ofInt s.moved.lane 0)))
  let xs ← (offsets.zip (chosen.zip others)).mapM fun (k, taken, other) => do
    if taken then readRef (← pointee t (← target.offset t k)) else pure other
  pure (.ofLanes s.moved xs)

/-- The locations of `n` values of the type `t` from `target` on. -/
def pointees (t : Ty) (target : PointerTarget) (n : Int) (vacant := false) : EvalM (List Ref) :=
  (List.range n.toNat).mapM fun (i : Nat) => do pointee t (← target.offset t i) vacant

/-- Copies the memory of `n` values of the type `t` from `src` to `target`,
which may overlap. That runs nothing of the type, and copies too what is not yet
a value. -/
def copyMemory (t : Ty) (target src : PointerTarget) (n : Int) : EvalM Unit := do
  let held ← (← pointees t src n (vacant := true)).mapM fun r => do
    let some v := ((← get).store[r.loc]?).bind (·.get r.path) | stuck "a copy of no value"
    pure v
  for (r, v) in (← pointees t target n (vacant := true)).zip held do writeRef r v

/-- Sets each byte of `n` values of the type `t` at `target` to `byte`. Zero
bytes make a value of a type with fields too. -/
def fillMemory (t : Ty) (target : PointerTarget) (byte : Nat) (n : Int) : EvalM Unit := do
  let size ← strideOf t
  let filled := match t with
    | .num _ | .bool => Value.ofBits t ((List.replicate size byte).foldl (fun k b => k * 256 + b) 0)
    | _ => none
  match filled with
  | some v => for r in ← pointees t target n (vacant := true) do writeRef r v
  | none =>
    let book := (← get).book
    match (if byte == 0 then zeroOf book partDepth t else none) with
    | some v => for r in ← pointees t target n (vacant := true) do writeRef r v
    | none => writeMemory (addressWord (← target.number t)) ⟨(List.replicate (size * n.toNat) byte.toUInt8).toArray⟩

/-- Compares the memory of `n` values of the type `t`: -1, 0 or 1, as the first
that differ say. Where the size of a value is a multiple of 4 these are numbers
of 4 bytes, and single bytes otherwise, both without a sign. -/
def compareMemory (t : Ty) (a b : PointerTarget) (n : Int) : EvalM Int := do
  let size ← strideOf t
  let count := size * n.toNat
  if count == 0 then return 0
  let xs ← readMemory (addressWord (← a.number t)) count
  let ys ← readMemory (addressWord (← b.number t)) count
  let step := if size % 4 == 0 then 4 else 1
  let part (bytes : ByteArray) (i : Nat) : Nat :=
    (List.range step).foldr (fun j k => k * 256 + ((bytes[i * step + j]?).getD 0).toNat) 0
  let differing := (List.range (count / step)).findSome? fun i =>
    if part xs i == part ys i then none else some (if part xs i < part ys i then -1 else 1)
  pure (differing.getD 0)

/-- What the methods of a pointer do with a value: `destroy` destroys one, `move`
gives what moving it gives, and `blank` is a value of a type that is still to be
built. -/
structure ValueSteps where
  destroy : Value → EvalM Unit
  move : Value → EvalM Value
  blank : Ty → EvalM Value

/-- A view of the `n` values of type `t` from `target` on. -/
def viewFrom (t : Ty) (target : PointerTarget) (n : Nat) : EvalM Result := do
  -- A view of nothing needs no memory, wherever it starts.
  if n == 0 then return .ref (← alloc (.view (← alloc (.list .empty 0)) 0 0))
  let r ← pointee t target
  let .elem i :: above := r.path.reverse
    | throw (.outside "a view of a value that is no element of a list or an array")
  pure (.ref (← alloc (.view { r with path := above.reverse } i n)))

/-- Runs the method `m` of a pointer to `target`, a value of type `t`, with
the arguments `vs`. A value that `unsafe_write` puts into memory moves there, and
moves again when `unsafe_take_pointee` takes it out. -/
def pointerRun (t : Ty) (target : PointerTarget) (m : Name) (vs : List Value) (steps : ValueSteps) :
    EvalM Result := do
  let moved (k : Int) : EvalM Result := do pure (.value (.pointer (← target.offset t k)))
  match m, vs with
  | "__getitem__", [] => do pure (.ref (← pointee t target))
  | "$offset", [k] => do pure (.ref (← pointee t (← target.offset t (← asInt k))))
  | "$span", [n] => do viewFrom t target (← asInt n).toNat
  | "$textBytes", [] => do
    viewFrom (.num (.int .uint8)) target (← readToZero (← target.number t).toNat longestText).toList.length
  | "$size", [] => do pure (.value (.int (← strideOf t)))
  | "$align", [] => do
    let some n := (← get).book.alignment t
      | throw (.outside s!"the alignment of a value of type {Print.tyText t}")
    pure (.value (.int n))
  | "$new", k :: alignment | "$stack", k :: alignment => do
    for a in alignment do
      if (← asInt a) > 64 then throw (.outside "memory at a multiple of more than 64 bytes")
    let r ← newMemory t (← asInt k) (← steps.blank t)
    noteReachable r.loc
    pure (.value (.pointer (.place r)))
  | "$copy", [.pointer src, n] => do
    copyMemory t target src (← asInt n)
    pure (.value .none)
  | "$fill", [b, n] => do
    fillMemory t target (b.bits?.getD 0) (← asInt n)
    pure (.value .none)
  | "$compare", [.pointer other, n] => do pure (.value (.int (← compareMemory t target other (← asInt n))))
  | "$held", [] => pure (.value (.pointer target))
  | "$free", [] | "unsafe_free", [] => do
    freeMemory (← match target with
      -- Memory for nothing has no place.
      | .place ⟨loc, [.elem 0]⟩ => do
        if (← get).book.arrays[loc]? matches some (.array _ 0) then pure ⟨loc, []⟩ else pointee t target (vacant := true)
      | _ => pointee t target (vacant := true))
    pure (.value .none)
  | "$address", [] => do pure (.value (.int (wrap (← target.number t))))
  | "$hex", [] => do
    pure (.value (.string (addressText (← target.number t))))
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
  | "$take", [] => do pure (.value (← take (← pointee t target)))
  | "unsafe_load", [] => do pure (.value (← readRef (← pointee t target)))
  | "unsafe_deinit_pointee", [] => do
    destroyRef (← pointee t target) steps.destroy
    pure (.value .none)
  | "unsafe_mut_cast", [] => pure (.value (.pointer target))
  -- The bytes of a text are characters of C at `ptr()`.
  | "unsafe_bitcast", [] | "unsafe_origin_cast", [] | "ptr", [] => do
    pure (.value (.pointer (.address (addressWord (← target.number t)))))
  | "as_imm", [] | "copy", [] | "$cText", [] | "$bytesAt", [] => pure (.value (.pointer target))
  | "$shown", [] => do
    let bytes ← readToZero (← target.number t).toNat longestText
    pure (.ref (← alloc (.string (← programText bytes.toList "a text for C"))))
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
  | _, args => match spreadMove? m with
    | some s => do pure (.value (← spreadLanes t target s args))
    | none => stuck s!"unknown method {m} of a pointer"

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

/-- The pointer that the method `m` of the list, the array, the view or the text at `r` gives to one of its
elements or bytes: the first, or the place behind the last of a list (#1219). -/
def elementPointer (m : Name) (r : Ref) : EvalM (Option Value) := do
  unless ["unsafe_ptr", "unsafe_ptr_mut", "as_c_string_span", "_storage_ptr", "_unsafe_next_uninit_ptr"].contains m do
    return none
  let element (r : Ref) (k : Nat) := some (.pointer (.place { r with path := r.path ++ [.elem k] }))
  match ← readRef r (elements := false) with
  | .list es _ => pure (element r (if m == "_unsafe_next_uninit_ptr" then es.length else 0))
  | .string _ => pure (element r 0)
  | .view o start _ => pure (element o start)
  | _ => pure none

/-- Calls the method `m` of the pointer to `target`, of type `t`, with the
arguments that `load` gives for its parameters. -/
def pointerCall (t : Option Ty) (target : PointerTarget) (m : Name) (args : List Expr)
    (load : List Param → List Expr → EvalM (List Arg)) (steps : ValueSteps) : EvalM Result := do
  let some (.listIter u k) := t | stuck "a pointer with no pointer type"
  let some sig := pointerMethod u k m args.length | stuck s!"unknown method {m} of a pointer"
  pointerRun u target m (← (← load sig.params args).mapM (·.read)) steps

end MojoGrimoire.Interp
