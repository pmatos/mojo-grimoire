import MojoGrimoire.Core.Library
import MojoGrimoire.Core.Number

/-!
The vectors of numbers (#1813).

`SIMD[DType.int32, 4]` holds four numbers of the type `Int32`, its lanes. A
vector of one lane is the number itself. One of another length is a struct
named by the text of its type, as a tuple is, whose one field no program can
name: the array of its lanes.

The operations on vectors are calls that no program can write
(`VectorCall`). Each is named by the operation, by the numbers that a program
writes in its brackets, and by the types of the vectors that it takes and
gives. A number has these operations too, as a vector of one lane.
-/

namespace MojoGrimoire.Core

/-- The type of a vector: the type of its lanes, and how many it has. -/
structure VectorTy where
  lane : NumTy
  length : Nat
  deriving DecidableEq, Repr

/-- The type as `SIMD` writes it: `SIMD[DType.int32, 4]`. -/
def VectorTy.name (v : VectorTy) : Name := s!"SIMD[DType.{v.lane.dtypeName}, {v.length}]"

/-- The vector type that `VectorTy.name` writes as `s`. -/
@[irreducible] def VectorTy.ofName? (s : Name) : Option VectorTy := do
  guard (s.startsWith "SIMD[DType." && s.endsWith "]")
  let [lane, length] := ((s.drop 11).dropEnd 1).toString.splitOn ", " | none
  pure ⟨← NumTy.ofDType? lane, ← length.toNat?⟩

/-- Whether `s` names a type of vectors that is declared as a struct. -/
@[irreducible] def isVectorName (s : Name) : Bool := s.startsWith "SIMD[DType." && (VectorTy.ofName? s).any (·.length != 1)

/-- The type of the vectors `v`: a number's, for one lane. -/
def VectorTy.ty (v : VectorTy) : Ty := if v.length == 1 then .num v.lane else .struct v.name

/-- The vector type that the type `t` is, where a number is one of one lane. -/
def Ty.vector? : Ty → Option VectorTy
  | .num t => some ⟨t, 1⟩
  | .struct s => (VectorTy.ofName? s).filter (·.length != 1)
  | _ => none

/-- The vector type of more than one lane that the type `t` is. -/
def Ty.lanes? (t : Ty) : Option VectorTy := if t matches .num _ then none else t.vector?

/-- The vectors of one `Bool` for each lane of `v`. -/
def VectorTy.mask (v : VectorTy) : VectorTy := ⟨.bool, v.length⟩

/-- Whether vectors may have as many lanes as `v`: a power of two, up to
32768. -/
def VectorTy.wellFormed (v : VectorTy) : Bool :=
  v.length != 0 && v.length == 2 ^ v.length.log2 && v.length ≤ 2 ^ 15

/-- The least number of lanes that stands for an unknown one, where a
declaration is checked for all values of its parameters. -/
def unknownLength : Nat := 10 ^ 15

/-- The least number that stands in a type for one below zero. -/
def negativeLength : Nat := 2 * unknownLength

/-- What stands in a type for the number `k` in its brackets. -/
def lengthOf (k : Int) : Nat := if k < 0 then negativeLength + k.natAbs else k.toNat

/-- The number in the brackets of a type for which `n` stands. -/
def writtenLength (n : Nat) : Int := if n ≥ negativeLength then -(n - negativeLength : Nat) else n

/-- Whether the number of lanes of `v` is not known. -/
def VectorTy.isOpen (v : VectorTy) : Bool := v.length ≥ unknownLength

/-- The field of a vector that holds its lanes. -/
def lanesField : Name := "$lanes"

/-- An operation on vectors: its name, which is that of the method or the
function where Mojo has one, the numbers in its brackets, the type `self` of
the vector it is called on, and a second type `to`: that of its result, or of
its other operand, as the operation says. -/
structure VectorCall where
  fn : Name
  args : List Int := []
  self : VectorTy
  to : VectorTy := self
  deriving DecidableEq, Repr

/-- Whether a number of lanes or a number in the brackets of `c` is not
known. -/
def VectorCall.isOpen (c : VectorCall) : Bool :=
  c.self.isOpen || c.to.isOpen || c.args.any (·.natAbs ≥ unknownLength)

/-- The start of the callee of every operation on vectors. -/
def vectorPrefix : Name := "$simd$"

/-- The callee of an operation on vectors whose result differs between two
builds of a program, or whose type has no name, which is outside the
subset. -/
def vectorOutside : Name := vectorPrefix ++ "outside"

/-- The callee of the construction `V(fill=b)` of the vector type that `s`
names. -/
def fillCallee (s : Name) : Name := "$fill " ++ s

/-- The start of the callee of `SIMD[t](…)`, which leaves the number of lanes
to its argument. -/
def anyLengthPrefix : Name := "$lanes "

/-- The start of the callee of `x.cast[t]()`, which is `SIMD[t](x)` for a number or a vector `x` alone (#2507). -/
def castPrefix : Name := "$cast "

/-- The type `t` of the lanes in the callee of `SIMD[t](…)` or of `x.cast[t]()`, if `f` is one. -/
def anyLengthOf? (f : Name) : Option NumTy := do
  NumTy.ofDType? (← f.dropPrefix? anyLengthPrefix <|> f.dropPrefix? castPrefix).toString

/-- A name of the vector type `v` for use inside an internal name. -/
def VectorTy.key (v : VectorTy) : Name := s!"{v.lane.dtypeName}:{v.length}"

/-- The vector type whose `VectorTy.key` is `s`. -/
def VectorTy.ofKey? (s : Name) : Option VectorTy := do
  let [lane, length] := s.splitOn ":" | none
  pure ⟨← NumTy.ofDType? lane, ← length.toNat?⟩

/-- The callee of an operation on vectors. -/
def VectorCall.name (c : VectorCall) : Name :=
  vectorPrefix ++ "$".intercalate [c.fn, ",".intercalate (c.args.map toString), c.self.key, c.to.key]

/-- The operation on vectors that the callee `f` names, if it is one. -/
@[irreducible] def VectorCall.ofName? (f : Name) : Option VectorCall := do
  guard (f.startsWith vectorPrefix)
  let [fn, args, self, to] := (f.drop vectorPrefix.length).toString.splitOn "$" | none
  let args ← if args.isEmpty then some [] else (args.splitOn ",").mapM (·.toInt?)
  pure ⟨fn, args, ← VectorTy.ofKey? self, ← VectorTy.ofKey? to⟩

/-- The methods and the functions of vectors whose brackets may hold one
value. -/
def vectorParameters : List Name :=
  ["cast", "slice", "insert", "shuffle", "rotate_left", "rotate_right", "shift_left", "shift_right", "reduce_add",
    "reduce_mul", "reduce_max", "reduce_min", "reduce_and", "reduce_or", "bitcast", "pack_bits"]

/-- The reductions, which take the number of lanes that they leave. -/
def reductionNames : List Name :=
  ["reduce_add", "reduce_mul", "reduce_and", "reduce_or", "reduce_max", "reduce_min"]

/-- The methods of vectors that are operations on them, but for those of an
operator. -/
def vectorMethods : List Name :=
  vectorParameters.filter (fun m => m != "bitcast" && m != "pack_bits") ++ ["eq", "ne", "lt", "le", "gt", "ge"] ++
    ["reduce_bit_count", "split", "deinterleave", "is_power_of_two", "to_bits", "reversed", "join", "interleave",
      "clamp", "fma", "select", "as_bytes"]

/-- Whether `m`, perhaps with arguments in brackets, names one of
`vectorMethods`. -/
@[irreducible] def isVectorMethod (m : Name) : Bool := vectorMethods.contains (m.takeWhile (· != '[')).toString

/-- The methods of a pointer to a number that read or write several, one
after the other in memory, as the lanes of a vector (#1903). -/
def laneMoves : List Name := ["unsafe_load", "unsafe_store"]

/-- The name of the method `m` of `laneMoves` for the vectors `v`. -/
def laneMoveName (m : Name) (v : VectorTy) : Name :=
  if v.length == 1 then m else s!"{m}${v.key}"

/-- The method and the type of vectors that `laneMoveName` gave the name
`m`. -/
@[irreducible] def laneMove? (m : Name) : Option (Name × VectorTy) := do
  let [fn, v] := m.splitOn "$" | none
  guard (laneMoves.contains fn)
  pure (fn, ← VectorTy.ofKey? v)

/-- Whether the brackets after the name `m` of a method may hold the number of
lanes of a vector. -/
@[irreducible] def takesLanes (m : Name) : Bool :=
  isVectorMethod m || laneMoves.contains (m.takeWhile (· != '[')).toString

/-! # Moving lanes -/

/-- The lanes that `shuffle` picks from `xs`, by their indices. An index past
the end starts again from the first lane. -/
def pickLanes {α : Type} (xs : List α) (indices : List Int) : Option (List α) :=
  indices.mapM fun i => if i < 0 then none else xs[i.toNat % xs.length]?

/-- `xs` turned to the left by `k` lanes, or to the right for a negative
`k`. -/
def turnLanes {α : Type} (xs : List α) (k : Int) : List α := xs.rotateLeft (k.emod xs.length).toNat

/-- `xs` moved to the left by `k` lanes, or to the right for a negative `k`,
where `zero` fills the lanes left free. -/
def moveLanes {α : Type} (zero : α) (xs : List α) (k : Int) : List α :=
  let free := List.replicate (min k.natAbs xs.length) zero
  if k ≥ 0 then xs.drop k.toNat ++ free else free ++ xs.take (xs.length - k.natAbs)

/-- The lanes of `xs` and `ys` in turn. -/
def interleaveLanes {α : Type} (xs ys : List α) : List α := (xs.zip ys).flatMap fun (x, y) => [x, y]

/-- The lanes of `xs` with an even index, and those with an odd one. -/
def deinterleaveLanes {α : Type} (xs : List α) : List α × List α :=
  let part (k : Nat) := xs.zipIdx.filterMap fun (x, i) => if i % 2 == k then some x else none
  (part 0, part 1)

/-- `xs` with the lanes `ys` in the place of its own from the index `i`. -/
def putLanes {α : Type} (xs ys : List α) (i : Nat) : List α := xs.take i ++ ys ++ xs.drop (i + ys.length)

/-- One step of a reduction: each lane of the first half of `xs` combined
with the one as far into the second half. -/
def halveLanes {m : Type → Type} [Monad m] {α : Type} (combine : α → α → m α) (xs : List α) : m (List α) :=
  let half := xs.length / 2
  ((xs.take half).zip (xs.drop half)).mapM fun (x, y) => combine x y

/-- The lanes `xs` reduced by `combine` to `k` of them. Each of the at most
`fuel` steps halves their number, so the lane `i` meets the lane `i + n / 2`
first, which the sum of floating-point numbers depends on. -/
def reduceLanes {m : Type → Type} [Monad m] {α : Type} (combine : α → α → m α) (k : Nat) :
    Nat → List α → m (List α)
  | 0, xs => pure xs
  | fuel + 1, xs => if xs.length ≤ k then pure xs else do reduceLanes combine k fuel (← halveLanes combine xs)

/-! # Bits -/

/-- The width of a value of the type `t` in memory, but for the boolean
scalar and the four-bit format, whose bits nothing here reads. -/
def NumTy.bits? : NumTy → Option Nat
  | .int k => some k.width
  | .float f => some f.width
  | .special .e8m0fnu => some 8
  | .bool | .special .e2m1fn => none

/-- The bits of a number as a natural number. -/
def Number.toBits? (x : Number) : Option Nat :=
  match x with
  | .int x => some x.bits.toNat
  | .float x => some x.bits.toNat
  | .special x => if x.format == .e8m0fnu then some x.bits.toNat else none
  | .bool _ | .literal _ => none

/-- The number of the type `t` with the low bits of `n`. -/
def Number.ofBits? (t : NumTy) (n : Nat) : Option Number :=
  match t with
  | .int k => some (.int (.ofInt k n))
  | .float f => some (.float (.ofBits f n))
  | .special .e8m0fnu => some (.special (.ofBits .e8m0fnu n))
  | .bool | .special .e2m1fn => none

/-- The numbers whose bits are those of `xs`, the first ones lowest, as `n`
numbers of the type `t`. -/
def recastBits? (xs : List Number) (t : NumTy) (n : Nat) : Option (List Number) := do
  let width ← t.bits?
  let joined ← xs.reverse.foldlM (init := 0) fun acc x => do
    pure ((acc <<< (← x.ty.bits?)) ||| (← x.toBits?))
  (List.range n).mapM fun i => Number.ofBits? t ((joined >>> (i * width)) % 2 ^ width)

/-- The number of bytes of a vector of the type `v`, if the bits of its lanes are
known. -/
def VectorTy.bytes? (v : VectorTy) : Option Nat := v.lane.bits?.map (· / 8 * v.length)

/-- The bytes of the numbers `xs`, those of the first one first, and of each the least
one first, or the greatest one if `big` holds (#2079). -/
def laneBytes? (big : Bool) (xs : List Number) : Option (List Number) :=
  List.flatten <$> xs.mapM fun x => do
    let bs ← recastBits? [x] (.int .uint8) ((← x.ty.bits?) / 8)
    pure (if big then bs.reverse else bs)

/-- The lanes of a vector of the type `v` with the bytes `bs` (`laneBytes?`). -/
def lanesOfBytes? (big : Bool) (v : VectorTy) (bs : List Number) : Option (List Number) := do
  let size := (← v.lane.bits?) / 8
  List.flatten <$> (List.range v.length).mapM fun i =>
    let own := (bs.drop (i * size)).take size
    recastBits? (if big then own.reverse else own) v.lane 1

/-- The number whose lowest bit is the first of `bs`. -/
def packTruths (bs : List Bool) : Nat := bs.reverse.foldl (fun acc b => 2 * acc + b.toNat) 0

/-- The unsigned integer type of `width` bits. -/
def unsignedOf? (width : Nat) : Option NumTy :=
  ([.uint8, .uint16, .uint32, .uint64, .uint128, .uint256].find? (·.width == width)).map .int

end MojoGrimoire.Core
