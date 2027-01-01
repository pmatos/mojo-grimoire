import MojoGrimoire.Core.Vector
import MojoGrimoire.Check.MathTypes
import MojoGrimoire.Check.OperatorNames

/-!
What the operations on vectors take and give (#1813,
`MojoGrimoire.Core.VectorCall`), and the conditions that they put on the
types and the numbers in their brackets.

An argument of another type than an operation takes is an error of the types.
A condition that does not hold is a violated constraint, which is found later,
at instantiation: a `Bool` or a fraction (`splat`, `inexact`) that becomes a
vector of lanes with no such value, an operator that the type of the lanes
lacks, an order between vectors of several lanes, a number of lanes that is no
power of two, or an offset outside the vector.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The binary operator whose method is `m`, but for `and` and `or`. -/
def binaryNamed? (m : Name) : Option BinOp :=
  [.add, .sub, .mul, .floorDiv, .mod, .div, .pow, .bitAnd, .bitOr, .bitXor, .shiftLeft, .shiftRight,
    .lt, .le, .gt, .ge, .eq, .ne].find? (binaryMethod · == m)

/-- The unary operator whose method is `m`, but for `not`. -/
def unaryNamed? (m : Name) : Option UnOp := [UnOp.neg, .pos, .invert].find? (unaryMethod · == m)

/-- The methods that compare two vectors lane by lane. -/
def maskMethods : List (Name × BinOp) :=
  [("eq", .eq), ("ne", .ne), ("lt", .lt), ("le", .le), ("gt", .gt), ("ge", .ge)]

/-- The reductions that combine two lanes by an operator. -/
def reductions : List (Name × BinOp) :=
  [("reduce_add", .add), ("reduce_mul", .mul), ("reduce_and", .bitAnd), ("reduce_or", .bitOr)]

/-- The types of the arguments and of the result of the operation `c`, if
there is one of its name. A function of numbers is one where it is not defined
on the type of the lanes (`mathConstrains`), and a call of its text otherwise. -/
def _root_.MojoGrimoire.Core.VectorCall.types (c : VectorCall) : Option (List Ty × Ty) :=
  let (n, v, t, to) := (c.self.length, c.self.ty, Ty.num c.self.lane, c.to.ty)
  if let some op := binaryNamed? c.fn then some ([v, to], if compares op then .bool else v)
  else if (unaryNamed? c.fn).isSome then some ([v], v)
  else if (maskMethods.lookup c.fn).isSome then some ([v, v], c.self.mask.ty)
  else if (reductions.lookup c.fn).isSome then some ([v], to)
  else match c.fn with
  | "lane" => some ([v, .int], t)
  | "store" => some ([v, .int, t], v)
  | "splat" => some ([.bool], to)
  | "inexact" => some ([.num (.float .float64)], to)
  | "fill" | "cast" | "scalar" | "reduce_max" | "reduce_min" | "slice" | "bitcast" | "pack_bits" | "to_bits" =>
    some ([v], to)
  | "lanes" => some (List.replicate n t, v)
  | "list" => some (List.replicate (c.args.headD 0).toNat t, v)
  | "__bool__" | "any" | "all" => some ([v], .bool)
  | "__contains__" => some ([v, t], .bool)
  | "reduce_bit_count" | "__len__" => some ([v], .int)
  | "select" => some ([v, to, to], to)
  | "insert" => some ([v, to], v)
  | "join" | "interleave" => some ([v, v], to)
  | "split" | "deinterleave" => some ([v], pairTy c.to)
  | "divmod" => some ([v, v], pairTy c.self)
  | "rotate_left" | "rotate_right" | "shift_left" | "shift_right" | "shuffle" | "reversed" | "__abs__" | "__round__"
  | "__floor__" | "__ceil__" | "__trunc__" => some ([v], v)
  | "shuffle2" => some ([v, v], v)
  | "min" | "max" => some (List.replicate (c.args.headD 2).toNat v, v)
  | "clamp" | "fma" => some ([v, v, v], v)
  | "is_power_of_two" => some ([v], c.self.mask.ty)
  | "as_bytes" => c.self.bytes?.map fun k => ([v], bytes k)
  | "from_bytes" => some ([bytes (c.args.getLastD 0).toNat], v)
  | f => mathTypes? f c.self
where
  /-- An array of `k` bytes. -/
  bytes (k : Nat) : Ty := .array (.num (.int .uint8)) k

/-- Whether the condition that the operation `c` puts on its types and its
numbers holds. -/
def _root_.MojoGrimoire.Core.VectorCall.holds (c : VectorCall) : Bool :=
  let (n, t, k) := (c.self.length, c.self.lane, c.args.headD 0)
  let whole := t.isInt || t == .bool
  -- Only whole numbers have an order with the greatest byte first.
  let ordered := k == 0 || t.isInt
  if let some op := binaryNamed? c.fn then
    if compares op then op == .eq || op == .ne || n == 1
    else hasOperator op t c.to.lane && (c.to == c.self || op == .pow && c.to.length == 1 && c.to.lane.isInt)
  else if let some op := unaryNamed? c.fn then (unaryConstraint op (.bool true) (.num t)).isNone
  else if let some op := reductions.lookup c.fn then
    (if op.isBitwise then whole else hasOperator op t t) && c.to.length ≤ n
  else match c.fn with
  | "splat" | "scalar" | "inexact" | "list" => false
  -- Of any other number of values they compare with `<` or `>`.
  | "min" | "max" => c.args.isEmpty
  | "fill" | "cast" => t == c.to.lane || hasConversion c.to.lane (.num t)
  | "reduce_max" | "reduce_min" => c.to.length ≤ n
  | "reduce_bit_count" => whole
  | "select" => t == .bool
  | "slice" => 0 ≤ k && k + c.to.length ≤ n
  | "insert" => 0 ≤ k && k + c.to.length ≤ n && k % c.to.length == 0
  | "split" | "deinterleave" => n ≥ 2
  | "rotate_left" | "rotate_right" => -n ≤ k && k < n
  | "shift_left" | "shift_right" => 0 ≤ k && k ≤ n
  | "shuffle" | "shuffle2" => c.args.length == n && c.args.all fun i => 0 ≤ i && i < 2 * n
  | "is_power_of_two" => t.isInt
  | "fma" | "divmod" => t != .bool
  | "bitcast" => t.bits?.any fun a => c.to.lane.bits?.any fun b => a * n == b * c.to.length
  | "as_bytes" => ordered
  | "from_bytes" => ordered && c.self.bytes?.map Int.ofNat == c.args.getLast?
  | "pack_bits" => c.to.lane.bits?.any fun b => unsignedOf? b == some c.to.lane && b * c.to.length == n
  | f => !mathConstrains f

/-- The signature of the callee `f` when it is an operation on vectors: it
reads its arguments. -/
def vectorSig (f : Name) : Option Signature := do
  let c ← VectorCall.ofName? f
  let (ts, r) ← c.types
  pure (readingSig ts r)

/-- Whether the vector `e` is a constant with one value in every lane: a number that is written, or a sum or another
operation of such vectors that is no call (`MojoGrimoire.Core.writtenResult?`). -/
def filledConstant : Nat → Expr → Bool
  | 0, _ => false
  | n + 1, e => match e with
    | .int _ | .num _ | .bool _ => true
    | .unary _ e | .place (.deref _ e) => filledConstant n e
    | .binary _ a b => filledConstant n a && filledConstant n b
    | .call f args => match VectorCall.ofName? f with
      | some c => (c.fn == "fill" || (unaryNamed? c.fn).isSome || (binaryNamed? c.fn).any (![.div, .floorDiv, .mod, .pow].contains ·)) &&
          args.all (filledConstant n)
      | none => false
    | _ => false

/-- Whether the index that `f` gives of the vector `e` is computed where it is written, for a vector that is a constant. -/
def constantVectorIndex (f : Name) (e : Expr) : Bool :=
  f == knownVectorIndex || f == vectorIndex && filledConstant 100 e

/-- The error of the index that `f` gives of the vector `e` of the type `t`: a constant whose lanes are `Int`s is converted
to one `Int`, which fails, before the condition on the lanes is read. -/
def vectorIndexError (f : Name) (t : Ty) (e : Expr) : CheckError :=
  if constantVectorIndex f e && t.vector?.any (·.lane == .int .int) then .typeMismatch .int t
  else .violatedConstraint t "__mlir_index__"

/-- The error of the operation on vectors that `f` names when its types or
its numbers break a condition, on the number of lanes first. A list literal
with another number of elements than lanes is one too, and so is the use of a
type that a variant does not have (`typeMissing`, #2059). None fails for an
unknown number. -/
def vectorFault (f : Name) : Option CheckError := do
  if f == typeMissing then return .violatedConstraint .unknown "Variant"
  let c ← VectorCall.ofName? f
  guard !c.isOpen
  if let some v := [c.self, c.to].find? (!·.wellFormed) then return .violatedConstraint v.ty "SIMD"
  if c.fn == "list" then return .noMatchingInit c.self.ty
  if c.holds then none else some (.violatedConstraint c.self.ty c.fn)

end MojoGrimoire.Check
