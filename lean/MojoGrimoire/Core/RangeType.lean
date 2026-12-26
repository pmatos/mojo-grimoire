import MojoGrimoire.Core.Program

/-!
The nominal result types of the three calls of `range` (#239). They are
standard-library structs, with the same field access, implicit copies
and register passing as a program's own structs. Their names cannot be
written as identifiers. The Boolean forms are needed during typing,
before the numeric constraint is checked at instantiation.
-/

namespace MojoGrimoire.Core

/-- Which overload supplied the range: an end, two endpoints, or two
endpoints and a step. -/
inductive RangeForm where
  | zero
  | sequential
  | strided
  deriving DecidableEq, Repr

/-- The form and scalar type together determine the identity of a range.
The scalar is a number type or `Bool`. -/
structure RangeType where
  form : RangeForm
  elem : Ty

/-- A standard range takes an end, two endpoints, or two endpoints and
an explicit step. A call of any other arity has no result. -/
def rangeArity (n : Nat) : Bool := 0 < n && n ≤ 3

/-- The type suggested by the number of bounds. A call of the wrong arity
has no result, but inference still needs a candidate while typing it. -/
def RangeType.ofArity (n : Nat) (elem : Ty) : RangeType :=
  ⟨match n with | 1 => .zero | 2 => .sequential | _ => .strided, elem⟩

/-- Whether a range of this form has elements of this type. An integer
type has every form, and a floating-point type wider than a byte needs an
explicit step (#1331, #1028). `Bool` and the other scalars have none. -/
def RangeType.supported (r : RangeType) : Bool :=
  match r.elem with
  | .num (.int _) => true
  | .num (.float f) => r.form == .strided && 8 < f.width
  | _ => false

/-- The kind of the elements of a range of integers. -/
def RangeType.kind (r : RangeType) : IntKind :=
  match r.elem with
  | .num (.int k) => k
  | _ => .int

/-- The name shown without type parameters in diagnostics. -/
def RangeType.baseName (r : RangeType) : Name :=
  match r.form with
    | .zero => "_ZeroStartingRange"
    | .sequential => "_SequentialRange"
    | .strided => "_StridedRange"

/-- The three names are private to the library. In particular,
`_ZeroStartingRange` in a program is an unrelated identifier. -/
def RangeType.name (r : RangeType) : Name :=
  r.baseName ++ "$" ++ (match r.elem with | .num t => t.key | _ => "Bool")

/-- The corresponding nominal type. -/
def RangeType.ty (r : RangeType) : Ty := .struct r.name

/-- The private names for the three forms and the scalar types
distinguished while typing the bounds. Those of `Int` come first. -/
def rangeNames : List (Name × RangeType) :=
  (Ty.int :: .bool :: (NumTy.all.erase (.int .int)).map .num).flatMap fun t =>
    [RangeForm.zero, .sequential, .strided].map fun k =>
      let r := RangeType.mk k t
      (r.name, r)

/-- The range of the name `s` whose elements have a number type that is a
parameter, or an integer type of C. -/
def paramRange? (s : Name) : Option RangeType := do
  let [_, key] := s.splitOn "$" | none
  let k ← IntKind.ofName? key
  guard k.unwritten
  [RangeForm.zero, .sequential, .strided].map (RangeType.mk · (.num (.int k))) |>.find? (·.name == s)

/-- Recognize only the names introduced for these structs. -/
def rangeType? : Ty → Option RangeType
  | .struct s => if s.contains '$' then rangeNames.lookup s <|> paramRange? s else none
  | _ => none

/-- The writable fields of each overload. Only the strided form has an
exhaustion flag, an `Int` even when its elements have another type. -/
def RangeType.fields (r : RangeType) : List (Name × Ty) :=
  match r.form with
  | .zero => [("curr", r.elem), ("end", r.elem)]
  | .sequential => [("start", r.elem), ("end", r.elem)]
  | .strided => [("start", r.elem), ("end", r.elem), ("step", r.elem), ("idx", .int)]

/-- The library declaration used for ordinary struct lookup. -/
def RangeType.decl (r : RangeType) : StructDecl :=
  { name := r.name, fields := r.fields, copying := .implicit, registerPassable := true
    fieldwiseInit := false, init := none, deinit := none, methods := []
    conformances := ["Movable", "Copyable", "ImplicitlyCopyable", "Deinitable", "Iterable", "Iterator", "Sized",
      "RegisterPassable", "TrivialRegisterPassable"] }

end MojoGrimoire.Core
