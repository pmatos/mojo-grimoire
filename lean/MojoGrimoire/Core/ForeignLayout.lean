import MojoGrimoire.Core.Foreign
import MojoGrimoire.Core.TypeLayout

/-!
How a value lies in the parts in which it passes to a C function (#1907).

A number or an address passes as it is. A struct, a tuple, an array and an
`Optional` pass their bytes, eight at a time, as if each eight were an argument of
their own. What lies in them does not matter, but for eight bytes of
floating-point numbers alone, which pass as such a number does. The bytes that
fill a value up to its size count too. A value of more than 16 bytes
crosses in memory, and so does one that no longer fits in the registers that the arguments
before it leave (`tests/sweep/c-calls/README.md`).
-/

namespace MojoGrimoire.Core

/-- A number or an address in a value: the byte of the value from which on it
lies, and its type. -/
structure ForeignPart where
  at_ : Nat
  ty : Ty

/-- The most bytes of a value that crosses in registers. -/
def foreignLimit : Nat := 16

/-- The registers that integers and addresses pass in, and those of floating-point
numbers. -/
def foreignRegisters : Nat × Nat := (6, 8)

/-- Whether what is of the kind `k` passes in a register of floating-point numbers. -/
def ForeignKind.isFloating (k : ForeignKind) : Bool := k matches .float64 | .float32

/-- Whether what is of the kind `k` crosses in memory. -/
def ForeignKind.inMemory (k : ForeignKind) : Bool := k matches .memory _

/-- The levels of structs in structs that a value has which a C function takes
or gives. -/
def foreignDepth : Nat := 100

/-- Whether a value of the type `t` passes as one number or one address, or not
at all, rather than by its bytes. An optional pointer passes the number of its address,
which is 0 for nothing. -/
def passesWhole (prog : Program) : Ty → Bool
  | .struct s => (heldPointer? prog s).isSome || holdsAddress s
  | .array .. | .string | .list _ | .listIter _ (.view _) => false
  | _ => true

/-- The layouts of the structs that a value of the type `t` is made of, at most
`fuel` levels down. -/
def layoutsIn (prog : Program) : Nat → Ty → List (Name × TypeLayout)
  | 0, _ => []
  | n + 1, .array t _ => layoutsIn prog n t
  | n + 1, .struct s =>
    match prog.structs.find? (·.name == heldStruct s) with
    | none => []
    | some sd =>
      let inner := sd.fields.flatMap fun (f, t) => layoutsIn prog n (heldBy f t)
      match structLayout inner sd ((prog.decorators.lookup sd.name).getD []) with
      | some l => (sd.name, l) :: inner
      | none => inner
  | _, _ => []

/-- The numbers and addresses in a value of the type `t` that starts at the byte
`start`, where `table` holds the layouts of the structs and `fuel` bounds the
depth. There are none to give for a type whose parts the model does not know. -/
def foreignParts (prog : Program) (table : List (Name × TypeLayout)) : Nat → Ty → Nat → Option (List ForeignPart)
  | 0, _, _ => none
  | n + 1, t, start => match t with
    | .noneType => some []
    | .bool | .listIter _ (.pointer ..) => some [⟨start, t⟩]
    -- A view is the address of what it shows, and its length.
    | .listIter _ (.view _) | .listIter _ (.held ..) => some [⟨start, t⟩, ⟨start + 8, .int⟩]
    | .num k => if k.foreignKind?.isSome || k matches .int .int128 | .int .uint128 then some [⟨start, t⟩] else none
    | .fn _ r _ => if (appliedGeneric? r).isSome then none else some [⟨start, t⟩]
    | .array u k => do
      let size := (← typeLayout table u).layout.size
      return (← (List.range k).mapM fun i => foreignParts prog table n u (start + i * size)).flatten
    | .struct s => do
      if passesWhole prog t then return [⟨start, t⟩]
      if s == staticName then return [⟨start, t⟩, ⟨start + 8, .int⟩]
      let sd ← prog.structs.find? (·.name == heldStruct s)
      guard !(isVariantName sd.name || (VectorTy.ofName? s).isSome)
      if isOptionalName sd.name then
        let (f, u) ← sd.fields.head?
        let held ← typeLayout table (heldBy f u)
        if isDescriptorTy prog (heldBy f u) then return ← foreignParts prog table n (heldBy f u) start
        guard !held.spare
        return (← foreignParts prog table n (heldBy f u) start) ++ [⟨start + held.layout.size, .bool⟩]
      return (← sd.fields.mapM fun (f, u) => do foreignParts prog table n u (start + (← fieldStart table sd f))).flatten
    | _ => none

/-- The kind that a value of the type `t` passes as one number or address. -/
def wholeKind? : Ty → Option ForeignKind
  | .bool => some .truth
  | .num t => t.foreignKind?
  | .fn _ r _ => if (appliedGeneric? r).isSome then none else some .address
  | .listIter _ (.pointer ..) => some .address
  | .struct _ => some .word
  | _ => none

/-- The kind of up to eight bytes of a value, of which the value has `left` from
there on, and in which numbers and addresses of the types `ts` lie. -/
def bytesKind (left : Nat) (ts : List Ty) : ForeignKind :=
  if !ts.isEmpty && ts.all (· matches .num (.float _)) then (if left ≤ 4 then .float32 else .float64)
  else if left == 1 then .oneByte
  else if left == 2 then .twoBytes
  else if left ≤ 4 then .half
  else .word

/-- The kinds that a value of the type `t` passes, if the model has them: none
for `None`, one for a number or an address, and those of its bytes for any other
value. -/
def foreignKinds (prog : Program) (t : Ty) : Option (List ForeignKind) := do
  if t == .noneType then return []
  if passesWhole prog t then return [← wholeKind? t]
  let table := layoutsIn prog foreignDepth t
  let size := (← typeLayout table t).layout.size
  if size > foreignLimit then return [.memory t]
  let parts ← foreignParts prog table foreignDepth t 0
  return (List.range ((size + 7) / 8)).map fun k =>
    bytesKind (size - 8 * k) ((parts.filter (·.at_ / 8 == k)).map (·.ty))

/-- The kinds that values of the types `ts` pass as the arguments of one call,
for a result of the kinds `result`. The place for a result that crosses in memory passes in
the first register. -/
def argumentKinds (prog : Program) (result : List ForeignKind) (ts : List Ty) : Option (List (List ForeignKind)) := do
  let (kinds, _) ← ts.foldlM (init := (([] : List (List ForeignKind)), (result.countP (·.inMemory), 0)))
    fun (done, (words, floats)) t => do
      let kinds ← foreignKinds prog t
      if kinds.any (·.inMemory) then return (kinds :: done, (words, floats))
      let after := (words + kinds.countP (!·.isFloating), floats + kinds.countP (·.isFloating))
      if passesWhole prog t || (after.1 ≤ foreignRegisters.1 && after.2 ≤ foreignRegisters.2) then
        return (kinds :: done, after)
      return ([.memory t] :: done, (words, floats))
  return kinds.reverse

end MojoGrimoire.Core
