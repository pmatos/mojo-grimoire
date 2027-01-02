import MojoGrimoire.Core.ForeignLayout
import MojoGrimoire.Interp.ForeignTextCalls
import MojoGrimoire.Interp.Operand

/-!
How values pass to a C function and back (#1907): each as the numbers of the
registers that they cross in (`MojoGrimoire.Core.ForeignLayout`).

Bytes that no part of a value fills are not defined, and neither are the upper
ones of a register that a number does not fill. So a register holds a number no
wider than what is known of it, a program that takes more than that is outside
the subset, and so is a call of a C function that does
(`tests/sweep/c-calls/README.md`).
-/

namespace MojoGrimoire.Interp

open MojoGrimoire.Core MojoGrimoire.Check

/-- The address of the bytes of `text`, which a view shows. What comes after them is not known, since the
view does not tell where in its text it starts (#1820). -/
def shownAddress (text : String) : EvalM Nat := do
  let bytes := text.toUTF8
  let address ← newBlock (bytes.size + 1)
  writeMemory address bytes
  pure address

/-- The numbers and addresses in the value `v` of the type `t`, where `fuel`
bounds the depth of its parts: those of its fields for a struct, those of its
elements for an array, the address for a pointer or a function, 0 for an optional pointer that
is nothing, -1 for an optional number of a file that is nothing, and nothing for `None`. An optional value has a flag after what it holds, which
is not known when it holds nothing, and a `StaticString`, as a view, is the address of its text and its length. -/
def heldNumbers (prog : Program) : Nat → Ty → Value → EvalM (List (Option Number))
  | _, .listIter t (.pointer ..), v => do
    let t := if t == foreignText then byteTy else t
    pure [some (.int (.ofInt .uint64 (← pointerAddress t v)))]
  | _, .listIter t _, v => do
    let (address, length) ← match v with
      | .string s => pure (← shownAddress s, s.utf8ByteSize)
      | .view o start length => pure (← pointerAddress t (.pointer (.place { o with path := o.path ++ [.elem start] })), length)
      | _ => throw (.outside "an argument of a C function that is no number and no address")
    pure [some (.int (.ofInt .uint64 address)), some (.int (.ofInt .int length))]
  | _, _, .none => pure []
  | _, _, .bool b => pure [some (.bool b)]
  | _, _, .fn f => do pure [some (.int (.ofInt .uint64 (← functionAddress f)))]
  | n + 1, .struct s, .struct _ fs => do
    if let (true, [(_, .string text)]) := (s == staticName, fs) then
      return [some (.int (.ofInt .uint64 (← literalAddress text))), some (.int (.ofInt .int text.utf8ByteSize))]
    if isOptionalName s then
      let some (.list vs _) := fs.lookup heldField | stuck "an optional value with no field"
      if let some t := heldPointer? prog s then
        return ← if vs.isEmpty then pure [some (.int (.ofInt .uint64 0))] else heldNumbers prog n t (vs.elem 0)
      let some sd := prog.structs.find? (·.name == heldStruct s) | stuck s!"unknown struct {s}"
      let some (f, t) := sd.fields.head? | stuck "an optional value with no field"
      let t := heldBy f t
      if isDescriptorTy prog t then
        return ← if vs.isEmpty then pure [some (.int (.ofInt .int32 (-1)))] else heldNumbers prog n t (vs.elem 0)
      if vs.isEmpty then
        let parts := foreignParts prog (layoutsIn prog foreignDepth t) foreignDepth t 0
        return (parts.getD []).map (fun _ => none) ++ [some (.bool false)]
      return (← heldNumbers prog n t (vs.elem 0)) ++ [some (.bool true)]
    let some sd := prog.structs.find? (·.name == heldStruct s) | stuck s!"unknown struct {s}"
    pure (← (sd.fields.zip fs).mapM fun ((_, t), (_, v)) => heldNumbers prog n t v).flatten
  | n + 1, .array t _, .list vs _ => do pure (← vs.toList.mapM (heldNumbers prog n t)).flatten
  | _, _, v => match v.number? with
    | some x => pure [some x]
    | none => throw (.outside "an argument of a C function that is no number and no address")

/-- The number of bytes of the number `x`. -/
def Number.size (x : Number) : Nat := (numberLayout x.ty).size

/-- The number that a register holds of which the first `known` bytes are, with the bits
`bits`: a floating-point one, or the widest integer that they hold. Where nothing
is known, it is a number narrower than any that a C function takes. -/
def registerNumber (floating : Bool) (known bits : Nat) : Number :=
  let type : NumTy :=
    if floating then .float (if known ≥ 8 then .float64 else if known ≥ 4 then .float32 else .float16)
    else .int (if known ≥ 8 then .uint64 else if known ≥ 4 then .uint32 else if known ≥ 2 then .uint16 else .uint8)
  .ofBits type bits

/-- What the numbers `held`, each with the byte from which on it lies, put in the
register of the kind `kind` for the eight bytes from `8 * k` on. -/
def registerOf (kind : ForeignKind) (held : List (Nat × Option Number)) (k : Nat) : Number :=
  let (known, bits) := held.foldl (init := (0, 0)) fun (known, bits) (at_, x) => match x with
    | some x =>
      let next := 8 * k + known
      if at_ ≤ next && next < at_ + Number.size x && known < 8 then
        let taken := min (at_ + Number.size x - next) (8 - known)
        (known + taken, bits + bytesAt x.bits (next - at_) taken <<< (8 * known))
      else (known, bits)
    | none => (known, bits)
  registerNumber kind.isFloating known bits

/-- The numbers that the value `v` of the type `t` puts in registers for a C
function, where `kinds` are the kinds that it passes: itself for a number or an address, and one for each
eight bytes of any other value. One that crosses in memory takes no register. -/
def foreignNumbers (prog : Program) (kinds : List ForeignKind) (t : Ty) (v : Value) : EvalM (List Number) := do
  if passesWhole prog t then return (← heldNumbers prog foreignDepth t v).filterMap id
  if kinds.any (·.inMemory) then return []
  let some parts := foreignParts prog (layoutsIn prog foreignDepth t) foreignDepth t 0
    | throw (.outside "an argument of a C function of a type with no known layout")
  let held := (parts.map (·.at_)).zip (← heldNumbers prog foreignDepth t v)
  pure (kinds.zipIdx.map fun (kind, k) => registerOf kind held k)

/-- The value of the type `t` that the numbers and addresses `xs` make, and what
is left of them. `fuel` bounds the depth of its parts. -/
def foreignValue (prog : Program) : Nat → Ty → List Number → Option (Value × List Number)
  | _, .noneType, xs => some (.none, xs)
  | _, .bool, .bool b :: xs => some (.bool b, xs)
  | _, .num _, x :: xs => some (.ofNumber x, xs)
  | _, .listIter _ (.pointer ..), x :: xs => some (.pointer (.address x.bits), xs)
  | fuel + 1, .array t k, xs => do
    let (vs, xs) ← (List.range k).foldlM (init := (([] : List Value), xs)) fun (vs, xs) _ => do
      let (v, xs) ← foreignValue prog fuel t xs
      pure (v :: vs, xs)
    pure (.packed vs.reverse, xs)
  | fuel + 1, .struct s, xs => do
    if let some t := heldPointer? prog s then
      let (v, xs) ← foreignValue prog fuel t xs
      return (.struct s [(heldField, .packed (if v matches .pointer (.address 0) then [] else [v]))], xs)
    guard (s != staticName)
    let sd ← prog.structs.find? (·.name == heldStruct s)
    if isOptionalName s then
      let (f, t) ← sd.fields.head?
      if isDescriptorTy prog (heldBy f t) then
        let (v, xs) ← foreignValue prog fuel (heldBy f t) xs
        return (.struct s [(heldField, .packed [v])], xs)
      let (v, .bool holds :: xs) ← foreignValue prog fuel (heldBy f t) xs | none
      return (.struct s [(heldField, .packed (if holds then [v] else []))], xs)
    let (fs, xs) ← sd.fields.foldlM (init := (([] : List (Name × Value)), xs)) fun (fs, xs) (f, t) => do
      let (v, xs) ← foreignValue prog fuel t xs
      pure (fs ++ [(f, v)], xs)
    pure (.struct s fs, xs)
  | _, _, _ => none

/-- The registers among `rs`, which a C function leaves its results in, that a
program takes results of the kinds `kinds` from: the next one of integers and
addresses, or the next one of floating-point numbers. -/
def resultRegisters (rs : ForeignResult) (kinds : List ForeignKind) : Option (List Number) := do
  let (taken, _) ← kinds.foldlM (init := (([] : List Number), rs)) fun (taken, rs) kind => do
    guard !kind.inMemory
    let x ← rs.find? fun x => (x matches .float _) == kind.isFloating
    pure (x :: taken, rs.erase x)
  pure taken.reverse

/-- The integer of the type `t` that takes more bytes than the first integer among
the results `rs` has. The function leaves the others undefined, so they are
missing (#1907). -/
def widerResult (t : Ty) (rs : ForeignResult) : Option Value := do
  guard (t matches .num (.int _))
  let x ← rs.find? fun x => !(x matches .float _)
  Value.ofBytes t ((List.range (numberSize t)).map fun i =>
    if i < Number.size x then some (bytesAt x.bits i 1) else none)

/-- The value of the type `t` that a program takes of the results `rs` of a C
function, unless it takes bytes that the function leaves undefined. A `Bool` is the
lowest bit of its byte. -/
def foreignResult (prog : Program) (t : Ty) (rs : ForeignResult) : Option Value :=
  whole <|> widerResult t rs
where
  /-- The value, of bytes that are all defined. -/
  whole : Option Value := do
    let registers ← resultRegisters rs (← foreignKinds prog t)
    let table := if passesWhole prog t then [] else layoutsIn prog foreignDepth t
    let xs ← (← foreignParts prog table foreignDepth t 0).mapM fun part => do
      let x ← registers[part.at_ / 8]?
      let type : NumTy := match part.ty with
        | .num t => t
        | .bool => .bool
        | _ => .int .uint64
      let size := (numberLayout type).size
      guard (part.at_ % 8 + size ≤ Number.size x)
      pure (Number.ofBits type (bytesAt x.bits (part.at_ % 8) size))
    return (← foreignValue prog foreignDepth t xs).1

end MojoGrimoire.Interp
