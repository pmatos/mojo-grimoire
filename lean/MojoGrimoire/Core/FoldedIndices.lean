import MojoGrimoire.Core.IntegerOps
import MojoGrimoire.Core.MlirNames

/-!
The operations on indices that the compiler computes where they are written (#2505).

An operation on constants is a constant itself when machines with indices of 32 bits and of 64 bits agree on it: both
give the same lowest 32 bits. A sum always is one, a quotient of large numbers is not, and no shift by 32 or more is.
The operands are constants too: indices, and those of numbers that are written, with the operators that
are no calls (`MojoGrimoire.Check.numbersConstant`).
-/

namespace MojoGrimoire.Core

/-- The number that the operation `op` gives for the constants `a` and `b`, if it is a constant. -/
def foldedResult? (op : Name) (a b : Int) : Option Int := do
  let shift := op.startsWith "sh"
  if shift && !(0 ≤ b && b < 32) then none
  let narrow (n : Int) := if op.endsWith "u" then n % 2 ^ 32 else n.bmod (2 ^ 32)
  let n ← indexResult .folded op a b
  let m ← indexResult .folded op (narrow a) (narrow b)
  if (n - m) % 2 ^ 32 == 0 then some (wrap n) else none

/-- What the operator `op` gives on two integers that are written, each with its type or the one of a literal. -/
def writtenResult? (op : BinOp) (a b : Option IntKind × Int) : Option (Option IntKind × Int) := do
  let i ← op.intOp?
  match a.1 <|> b.1 with
  | none => match i.evalLiteral a.2 b.2 literalBits with
    | .value n => some (none, n)
    | _ => none
  | some k =>
    if op == .floorDiv || op == .mod || op == .pow || a.1.any (· != k) || b.1.any (· != k) then none else
    match i.eval (.ofInt k a.2) (.ofInt k b.2) with
    | .ok x => some (some k, x.toInt)
    | .error _ => none

/-- The number `n` converted to the type `k`, where that is no call: a literal, or a number of this type. -/
def writtenAs? (k : IntKind) (n : Option IntKind × Int) : Option (Option IntKind × Int) :=
  match n.1 with
  | none => some (some k, (ScalarInt.ofInt k n.2).toInt)
  | some j => if j == k then some n else none

mutual

/-- The integer that the expression `e` gives of numbers that are written, with its type, which a literal has none of.
`fuel` bounds the depth. -/
def writtenNumber? : Nat → Expr → Option (Option IntKind × Int)
  | 0, _ => none
  | fuel + 1, e => match e with
    | .int n => some (none, n)
    | .num (.int x) => some (some x.kind, x.toInt)
    | .unary op a => do
      let (k, n) ← writtenNumber? fuel a
      let made (n : Int) := (k, k.elim n fun k => (ScalarInt.ofInt k n).toInt)
      match op with
      | .neg => some (made (-n))
      | .invert => some (made (-n - 1))
      | .pos => some (k, n)
      | .cast (.int j) => writtenAs? j (k, n)
      | _ => none
    | .binary op a b => do writtenResult? op (← writtenNumber? fuel a) (← writtenNumber? fuel b)
    | .call f [a] =>
      if f == mlirValueOf then (foldedIndex? fuel a).map fun (n, _) => (some .int, n) else do
      writtenAs? (← IntKind.ofName? f) (← writtenNumber? fuel a)
    | _ => none

/-- The value of the expression `e` of the type `__mlir_type.index` that the compiler knows from what is written there,
and whether nothing of it runs: a constant, the index of a number, or an operation on such operands that is a constant
(`foldedResult?`). A product with a zero on the right is one too. `fuel` bounds the depth. -/
def foldedIndex? : Nat → Expr → Option (Int × Bool)
  | 0, _ => none
  | fuel + 1, e => match e with
    | .method (.deref _ e) "__mlir_index__" [] => (writtenNumber? fuel e).map fun (_, n) => (wrap n, true)
    | .call f args =>
      if let (true, [a]) := (f == machineIndexName, args) then (writtenNumber? fuel a).map fun (_, n) => (wrap n, true) else
      match (mlirCallee? f).bind fun op => (op.dropPrefix? "index.").map (·.toString) with
      | none => none
      | some "constant" => if args.any (attributeOf? · == some "_properties") then none else args.findSome? fun a => match a with
        | .call g [v] => if mlirAttributeName? g == some "value" then foldedIndex? fuel v else none
        | _ => none
      | some op => match args.filter fun a => (attributeOf? a).isNone with
        | [a, b] => match op, foldedIndex? fuel a, foldedIndex? fuel b with
          | _, some (m, p), some (n, q) => (foldedResult? op m n).map fun r => (r, p && q)
          | "mul", none, some (0, _) => some (0, false)
          | _, _, _ => none
        | _ => none
    | _ => none

end

/-- The integer that the expression `e` gives of numbers that are written. -/
def writtenSum? (e : Expr) : Option Int := (writtenNumber? 100 e).map (·.2)

end MojoGrimoire.Core
