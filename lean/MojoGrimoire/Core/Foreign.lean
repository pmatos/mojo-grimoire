import MojoGrimoire.Core.Comptime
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

/-- The name that stands for the C function `f`. -/
def foreignName (f : Name) : Name := foreignPrefix ++ f

/-- The C function that the name `x` stands for, if it stands for one. -/
def foreignFunction? (x : Name) : Option Name := (x.dropPrefix? foreignPrefix).map (·.toString)

/-- The C function that the callee `c` is, if it is one. -/
def foreignCallee? : Expr → Option Name
  | .funRef x => foreignFunction? x
  | _ => none

/-- The types of C that are number types of Mojo under another name. The
others that `std.ffi` has, such as `c_char` and `c_long`, are types of their
own. -/
def foreignTypes : List (Name × NumTy) :=
  [("c_short", .int .int16), ("c_ushort", .int .uint16), ("c_int", .int .int32), ("c_uint", .int .uint32),
   ("c_uchar", .int .uint8), ("c_size_t", .int .uint), ("c_ssize_t", .int .int), ("c_pid_t", .int .int32),
   ("c_float", .float .float32), ("c_double", .float .float64)]

/-- What a text for C, Mojo's `CStringSpan`, points to: bytes with a zero byte
after them (#1907). A text for C is a pointer to it in the model. No source can
write the name, which has a space. -/
def foreignText : Ty := .struct "C text"

/-- The type of the characters of a text for C, Mojo's `c_char` (#1907), of
which the model has only pointers. -/
def foreignChar : Ty := .struct "C character"

/-- The types that a program has only as the target of a pointer. -/
def foreignTexts : List Ty := [foreignText, foreignChar]

/-- Whether `t` is the type of a text for C. -/
def isForeignText : Ty → Bool
  | .listIter t (.pointer ..) => t == foreignText
  | _ => false

/-- What the import of `x` from `std.ffi` declares: a constant that is a type,
or `external_call`, which has no value of its own. -/
def foreignImport? (x : Name) : Option CtConst :=
  let declared (value : Option Expr) : CtConst := ⟨none, x, {}, .unknown, value, 0⟩
  if x == externalCall then some (declared none)
  else (foreignTypes.lookup x).map fun t => declared (some (typeValue (.num t)))

/-- Whether the constant `c` is what an import from `std.ffi` declares. -/
def CtConst.isForeign (c : CtConst) : Bool := foreignImport? c.name == some c

/-- The kinds of what passes between a program and a C function. Two calls of
one C function agree on the kinds and not on the types: signed and unsigned
numbers of 32 and of 64 bits are of one kind. A function passes its address. -/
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

/-- The kinds of the numbers and addresses that a value of the type `t` holds,
where `fuel` bounds the depth of its fields: none for `None`. -/
def foreignParts (prog : Program) : Nat → Ty → Option (List ForeignKind)
  | _, .noneType => some []
  | _, .bool => some [.truth]
  | _, .num t => t.foreignKind?.map ([·])
  | _, .fn _ r _ => if (appliedGeneric? r).isSome then none else some [.address]
  | _, .listIter _ (.pointer ..) => some [.address]
  | n + 1, .array t k => (foreignParts prog n t).map fun ks => (List.replicate k ks).flatten
  | n + 1, .struct s => do
    let sd ← prog.structs.find? (·.name == s)
    return (← sd.fields.mapM fun (_, t) => foreignParts prog n t).flatten
  | _, _ => none

/-- The kinds that a value of the type `t` passes, if the model has them. A
struct, a tuple or an array passes its bytes, by words: the model has those of
which each word is one number of the size of a word, two at most, and one that
holds a single number of 32 bits. -/
def foreignKinds (prog : Program) (t : Ty) : Option (List ForeignKind) := do
  let ks ← foreignParts prog (prog.structs.length + 1) t
  let words := !ks.isEmpty && ks.length ≤ 2 && ks.all fun k => k == .word || k == .float64 || k == .address
  guard (!(t matches .struct _ | .array ..) || words || ks == [.half])
  return ks

end MojoGrimoire.Core
