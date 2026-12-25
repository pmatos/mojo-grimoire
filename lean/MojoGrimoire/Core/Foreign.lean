import MojoGrimoire.Core.Comptime
import MojoGrimoire.Core.Optional
import MojoGrimoire.Core.Program
import MojoGrimoire.Core.Tuple

/-!
Calls of C functions (#1907): `external_call["labs", Int](n)`, and what a file
imports from `std.ffi` for them.

A C function is a function value whose name no source can write, of a type
with the conventions of C. Its parameters are what each call passes, since no
declaration of the function is there to say what it takes. So every call of
one C function must pass and take values of the same kinds
(`ForeignKind`), and the program is rejected else.
-/

namespace MojoGrimoire.Core

/-- The name of the function of `std.ffi` that calls a C function. -/
def externalCall : Name := "external_call"

/-- The start of the names that stand for C functions. -/
def foreignPrefix : String := "$c:"

/-- The name that stands for the C function `f`. `fixed` is how many of the
arguments the call says are not among those of which `f` takes any number
(#2086). It stands after a slash, which no name of C has. -/
def foreignName (f : Name) (fixed : Option Nat := none) : Name :=
  foreignPrefix ++ f ++ (fixed.map fun n => s!"/{n}").getD ""

/-- The C function that the name `x` stands for, if it stands for one. -/
def foreignFunction? (x : Name) : Option Name :=
  (x.dropPrefix? foreignPrefix).map fun rest => (rest.takeWhile (· != '/')).toString

/-- How many arguments the call says are fixed that calls the C function `x`. -/
def foreignFixed? (x : Name) : Option Nat := ((x.splitOn "/")[1]?).bind (·.toNat?)

/-- The C function that the callee `c` is, if it is one. -/
def foreignCallee? : Expr → Option Name
  | .funRef x => foreignFunction? x
  | _ => none

/-- The types of C that are number types of Mojo under another name. The last
five are types of their own in Mojo, with the values and the operations of the
type given here. -/
def foreignTypes : List (Name × NumTy) :=
  [("c_short", .int .int16), ("c_ushort", .int .uint16), ("c_int", .int .int32), ("c_uint", .int .uint32),
   ("c_uchar", .int .uint8), ("c_size_t", .int .uint), ("c_ssize_t", .int .int), ("c_pid_t", .int .int32),
   ("c_float", .float .float32), ("c_double", .float .float64), ("c_char", .int .int8), ("c_long", .int .int64),
   ("c_ulong", .int .uint64), ("c_long_long", .int .int64), ("c_ulong_long", .int .uint64)]

/-- What a text for C, Mojo's `CStringSpan`, points to: bytes with a zero byte
after them (#1907). A text for C is a pointer to it in the model. No source can
write the name, which has a space. -/
def foreignText : Ty := .struct "C text"

/-- The type of the characters of a text for C, Mojo's `c_char`. -/
def foreignChar : Ty := .num (.int .int8)

/-- The name of the type of a text for C in the library (#2086). -/
def foreignTextName : Name := "CStringSpan"

/-- The types of pointers to what no type says, by what they may do, Mojo's
`OpaquePointer` (#2086). -/
def opaqueNames : List (Name × PointerKind) :=
  [("OpaquePointer", .inferred), ("MutOpaquePointer", .changing), ("ImmOpaquePointer", .reading)]

/-- The names of `std.ffi` for the number of the last error (#2086): its type,
and the functions that give and set it. -/
def errorNames : List Name := ["ErrNo", "get_errno", "set_errno"]

/-- Whether `t` is the type of a text for C. -/
def isForeignText : Ty → Bool
  | .listIter t (.pointer ..) => t == foreignText
  | _ => false

/-- What the import of `x` from `std.ffi` declares: a constant that is a type,
or `external_call`, which has no value of its own. -/
def foreignImport? (x : Name) : Option CtConst :=
  let declared (value : Option Expr) : CtConst := { owner := none, name := x, sig := {}, ty := .unknown, value, before := 0 }
  if x == externalCall then some (declared none)
  else (foreignTypes.lookup x).map fun t => declared (some (typeValue (.num t)))

/-- Whether the constant `c` is what an import from `std.ffi` declares. -/
def CtConst.isForeign (c : CtConst) : Bool := foreignImport? c.name == some c

/-- The kinds of what passes between a program and a C function. Two calls of
one C function agree on the kinds and not on the types: signed and unsigned
numbers of 32 and of 64 bits are of one kind. A function passes its address.
`rest` is no value: it says that any others may follow (#2086). -/
inductive ForeignKind where
  | word
  | half
  | int16
  | uint16
  | int8
  | uint8
  | truth
  | float64
  | float32
  | address
  | rest
  deriving DecidableEq, Repr

/-- The kinds that a number of the type `t` passes, if the model has them. -/
def NumTy.foreignKind? : NumTy → Option ForeignKind
  | .int .int | .int .uint | .int .int64 | .int .uint64 => some .word
  | .int .int32 | .int .uint32 => some .half
  | .int .int16 => some .int16
  | .int .uint16 => some .uint16
  | .int .int8 => some .int8
  | .int .uint8 => some .uint8
  | .bool => some .truth
  | .float .float64 => some .float64
  | .float .float32 => some .float32
  | _ => none

/-- The type of the pointers that the optional values of the type named `s` hold,
if they hold pointers. -/
def heldPointer? (prog : Program) (s : Name) : Option Ty := do
  guard (isOptionalName s)
  let sd ← prog.structs.find? (·.name == heldStruct s)
  let (_, .list t) ← sd.fields.find? (·.1 == heldField) | none
  match t with
  | .listIter _ (.pointer ..) => some t
  | _ => none

/-- Whether `s` names, as a program writes it, the type of the optional values
that hold a pointer or a text for C. -/
def holdsAddress (s : Name) : Bool :=
  let held := ((s.drop "Optional[".length).takeWhile (· != '[')).toString
  s.startsWith "Optional[" &&
    (["Pointer", "MutPointer", "ImmPointer", "CStringSpan"].contains held || (opaqueNames.lookup held).isSome)

/-- The kinds of the numbers and addresses that a value of the type `t` holds,
where `fuel` bounds the depth of its fields: none for `None`. An optional
pointer passes the number of its address, which is 0 for nothing. -/
def foreignParts (prog : Program) : Nat → Ty → Option (List ForeignKind)
  | _, .noneType => some []
  | _, .bool => some [.truth]
  | _, .num t => t.foreignKind?.map ([·])
  | _, .fn _ r _ => if (appliedGeneric? r).isSome then none else some [.address]
  | _, .listIter _ (.pointer ..) => some [.address]
  | n + 1, .array t k => (foreignParts prog n t).map fun ks => (List.replicate k ks).flatten
  | n + 1, .struct s => do
    if (heldPointer? prog s).isSome || holdsAddress s then return [.word]
    let sd ← prog.structs.find? (·.name == heldStruct s)
    return (← sd.fields.mapM fun (_, t) => foreignParts prog n t).flatten
  | _, _ => none

/-- The kinds that a value of the type `t` passes, if the model has them. A
struct, a tuple or an array passes its bytes, by words: the model has those of
which each word is one number of the size of a word, two at most, one that
holds a single number of 32 bits, and as a `result` one of two such numbers. -/
def foreignKinds (prog : Program) (t : Ty) (result := false) : Option (List ForeignKind) := do
  let ks ← foreignParts prog (prog.structs.length + 1) t
  let words := !ks.isEmpty && ks.length ≤ 2 && ks.all fun k => k == .word || k == .float64 || k == .address
  guard (!(t matches .struct _ | .array ..) || words || ks == [.half] || result && ks == [.half, .half])
  return ks

end MojoGrimoire.Core
