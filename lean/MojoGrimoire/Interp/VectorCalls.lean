import MojoGrimoire.Check.VectorCalls
import MojoGrimoire.Core.NumberFunctions
import MojoGrimoire.Interp.Operators

/-!
What the operations on vectors give (#1813, `MojoGrimoire.Core.VectorCall`).

Each lane does what a number of its type does, so an operation that is
outside the subset on one number is so on a vector with that number in a
lane. The lanes of a reduction meet in halves (`reduceLanes`).
-/

namespace MojoGrimoire.Interp

open MojoGrimoire.Core MojoGrimoire.Check

/-- The lanes of a vector, or the one lane that a number is. -/
def Value.lanes? : Value → Option (List Value)
  | .struct _ [(_, .list es _)] => some es.toList
  | v => v.number?.map fun x => [.ofNumber x]

/-- The vector of the type `v` with the lanes `xs`: a number, for one lane. -/
def Value.ofLanes (v : VectorTy) (xs : List Value) : Value :=
  match v.length, xs with
  | 1, [x] => x
  | _, _ => .struct v.name [(lanesField, .packed xs)]

/-- The boolean scalar `b`. -/
def laneTruth (b : Bool) : Value := .num (.bool b)

/-- Whether the lane `x` is not zero. -/
def laneHolds (x : Value) : Bool := (truthOf x).getD false

/-- The greater of two lanes, or the lesser one unless `greatest`. A NaN
loses against a number. -/
def chosenLane (greatest : Bool) (x y : Value) : EvalM Value := do
  if ← asTruth (← binary .ne x x) then return y
  if ← asTruth (← binary .ne y y) then return x
  if ← asTruth (← binary (if greatest then .gt else .lt) x y) then pure x else pure y

/-- The lane `x` with a function of floating-point numbers applied to it,
and rounded to its type. An integer is whole. -/
def wholeLane (f : FloatNumber → FloatNumber) (x : Value) : Value :=
  match x with
  | .num (.float x) => .num (.float (.round x.format (f x.value)))
  | x => x

/-- The magnitude of the lane `x`. -/
def absoluteLane (x : Value) : EvalM Value := do
  let some n := x.number? | stuck "the magnitude of a value that is no number"
  if n matches .bool _ then return x
  let zero := Value.ofNumber (.ofInt n.ty 0)
  if ← asTruth (← binary .le x zero) then binary .sub zero x else pure x

/-- `x * y + z`, rounded once. -/
def fusedLane (x y z : Value) : EvalM Value :=
  match x, y, z with
  | .num (.float x), .num (.float y), .num (.float z) =>
    pure (.num (.float (.round x.format ((x.value.mul y.value).add z.value))))
  | _, _, _ => do binary .add (← binary .mul x y) z

/-- How many bits of the integer or the boolean scalar `x` are set. -/
def bitCount (x : Value) : Nat :=
  match x.number? with
  | some (.int x) => ((List.range x.kind.width).filter x.bits.toNat.testBit).length
  | some (.bool b) => b.toNat
  | _ => 0

/-- Whether the integer `x` is a power of two. -/
def isPowerOfTwo (x : Value) : Bool :=
  match x.number? with
  | some (.int x) => x.toInt > 0 && x.toInt == 2 ^ x.toInt.toNat.log2
  | _ => false

/-- The numbers of the lanes `xs` with the same bits as lanes of `v`. -/
def recastLanes (xs : List Value) (v : VectorTy) : EvalM (List Value) := do
  let some ys := (xs.mapM Value.number?).bind fun ns => recastBits? ns v.lane v.length | stuck "lanes without bits"
  pure (ys.map .ofNumber)

/-- The text of a vector, `[1, 2]`, or of the one number that it is. -/
def lanesText (v : VectorTy) (xs : List Value) (repr : Bool) : String :=
  let inner := ", ".intercalate (xs.map Value.show)
  if repr then v.name ++ "(" ++ inner ++ ")" else if v.length == 1 then inner else "[" ++ inner ++ "]"

/-- An access to a lane past the end is outside the subset: the compiler
checks no index, and what the program then reads or changes is garbage. -/
def laneIndex (n : Nat) (i : Value) : EvalM Nat := do
  let some i := i.toInt | stuck "a lane at an index that is no `Int`"
  if 0 ≤ i && i < n then pure i.toNat
  else throw (.outside "a lane of a vector at an index past its end")

/-- What the operation `c` gives, of the lanes `xs` of its first argument and
those of the others, `rest`. -/
def laneResult (c : VectorCall) (xs : List Value) (rest : List (List Value)) : EvalM (List Value) := do
  let zero := Value.ofNumber (.ofInt c.self.lane 0)
  let k := c.args.headD 0
  let zip (f : Value → Value → EvalM Value) : List Value → EvalM (List Value)
    | [y] => xs.mapM (f · y)
    | ys => (xs.zip ys).mapM fun (x, y) => f x y
  let reduce (f : Value → Value → EvalM Value) := reduceLanes f c.to.length c.self.length xs
  if let some op := unaryNamed? c.fn then return ← xs.mapM (unary op)
  if let some op := reductions.lookup c.fn then return ← reduce (binary op)
  match c.fn, rest with
  | "fill", [] | "cast", [] => do
    let ys ← xs.mapM (unary (.cast c.to.lane))
    pure (if c.fn == "fill" then List.replicate c.to.length (ys.headD zero) else ys)
  | "reduce_max", [] | "reduce_min", [] => reduce (chosenLane (c.fn == "reduce_max"))
  | "slice", [] => pure ((xs.drop k.toNat).take c.to.length)
  | "insert", [ys] => pure (putLanes xs ys k.toNat)
  | "join", [ys] => pure (xs ++ ys)
  | "interleave", [ys] => pure (interleaveLanes xs ys)
  | "rotate_left", [] => pure (turnLanes xs k)
  | "rotate_right", [] => pure (turnLanes xs (-k))
  | "reversed", [] => pure xs.reverse
  | "shift_left", [] => pure (moveLanes zero xs k)
  | "shift_right", [] => pure (moveLanes zero xs (-k))
  | "shuffle", [] | "shuffle2", [_] => do
    let some ys := pickLanes (xs ++ rest.flatten) c.args | stuck "a shuffle past the lanes"
    pure ys
  | "select", [ys, zs] => pure ((xs.zip (ys.zip zs)).map fun (x, y, z) => if laneHolds x then y else z)
  | "min", [ys] | "max", [ys] => zip (chosenLane (c.fn == "max")) ys
  | "clamp", [ys, zs] => (xs.zip (ys.zip zs)).mapM fun (x, y, z) => do chosenLane true (← chosenLane false x z) y
  | "fma", [ys, zs] => (xs.zip (ys.zip zs)).mapM fun (x, y, z) => fusedLane x y z
  | "is_power_of_two", [] => pure (xs.map fun x => laneTruth (isPowerOfTwo x))
  | "__abs__", [] => xs.mapM absoluteLane
  | "__round__", [] => pure (xs.map (wholeLane .nearest))
  | "__floor__", [] => pure (xs.map (wholeLane .floor))
  | "__ceil__", [] => pure (xs.map (wholeLane fun x => x.neg.floor.neg))
  | "__trunc__", [] => pure (xs.map (wholeLane .trunc))
  | "bitcast", [] | "to_bits", [] => recastLanes xs c.to
  | "pack_bits", [] => do
    let some t := unsignedOf? c.self.length | stuck "a mask of that many lanes"
    recastLanes [.ofNumber (.ofInt t (packTruths (xs.map laneHolds)))] c.to
  | m, [ys] => do
    if let some op := maskMethods.lookup m then
      return ← zip (fun x y => do pure (laneTruth (← asTruth (← binary op x y)))) ys
    let some op := binaryNamed? m | stuck s!"unknown operation {m}"
    zip (binary op) ys
  | m, _ => stuck s!"unknown operation {m}"

/-- The two vectors that the operation `c` gives, if it gives a tuple. -/
def pairResult? (c : VectorCall) (xs : List Value) (rest : List (List Value)) :
    Option (EvalM (List Value × List Value)) :=
  match c.fn, rest with
  | "split", [] => some (pure (xs.splitAt (c.self.length / 2)))
  | "deinterleave", [] => some (pure (deinterleaveLanes xs))
  | "divmod", [_] => some do
    pure (← laneResult { c with fn := "__floordiv__" } xs rest, ← laneResult { c with fn := "__mod__" } xs rest)
  | _, _ => none

/-- The value of the operation on vectors `c`, whose signature has the
result `t`, of the arguments `args`. -/
def vectorResult (c : VectorCall) (t : Ty) (args : List Value) : EvalM Value := do
  if c.fn == "lanes" then return .ofLanes c.self (args.map fun x => ((x.number?.map .ofNumber).getD x))
  let some (xs :: rest) := args.mapM (·.lanes?) | stuck "an operation on a value that is no vector"
  match c.fn, args with
  | "lane", [_, i] => return (xs[← laneIndex xs.length i]?).getD .uninit
  | "store", [_, i, _] =>
    return .ofLanes c.self (xs.set (← laneIndex xs.length i) ((rest.getLastD []).headD .uninit))
  | "text", _ => return .string (lanesText c.self xs false)
  | "repr", _ => return .string (lanesText c.self xs true)
  | "any", _ | "__bool__", _ => return .bool (xs.any laneHolds)
  | "all", _ => return .bool (xs.all laneHolds)
  | "__len__", _ => return .int xs.length
  | "reduce_bit_count", _ => return .int ((xs.map bitCount).sum : Nat)
  | "__contains__", _ => return .bool (← xs.anyM fun x => do asTruth (← binary .eq x (rest.flatten.headD .uninit)))
  | _, _ => pure ()
  if let some op := (binaryNamed? c.fn).filter compares then
    let truths ← (xs.zip rest.flatten).mapM fun (x, y) => do asTruth (← binary (if op == .ne then .eq else op) x y)
    return .bool (if op == .ne then !truths.all id else truths.all id)
  if let some pair := pairResult? c xs rest then
    let (ys, zs) ← pair
    let half : VectorTy := { c.self with length := ys.length }
    let .struct s := t | stuck "a tuple of vectors"
    return .struct s [("0", .ofLanes half ys), ("1", .ofLanes half zs)]
  let some to := t.vector? | stuck "an operation on vectors with another result"
  pure (.ofLanes to (← laneResult c xs rest))

end MojoGrimoire.Interp
