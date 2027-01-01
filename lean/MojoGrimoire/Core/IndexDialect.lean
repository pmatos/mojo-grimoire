import MojoGrimoire.Core.Types

/-!
The operations of MLIR's `index` dialect on the type `__mlir_type.index` (#2505), whose
values are integers of 64 bits.

Each takes two indices and gives one. A result that has more than 64 bits keeps the
lowest. `s` at the end of a name reads the operands as signed numbers, and `u` as
numbers without a sign.

An operation has no result where the processor has none: a division by zero, the
smallest index divided by -1, and a shift by a count outside 0 to 63. Code that runs
while the program is built has a result for the last two, but none for some divisions of
numbers past 32 bits (`agreedResult?`). `ceildivs` rounds in another way each time
(`wrappedQuotientUp`, `builtQuotientUp`, `inlinedQuotientUp?`).
-/

namespace MojoGrimoire.Core

/-- When an operation on indices is computed: by the program as it runs; where it is written, when its operands are
constants, with indices of `bits` bits; by a function that runs while the program is built; or in the place of a call of
a function with `@always_inline("builtin")` whose arguments are known. -/
inductive IndexPhase where
  | running
  | folded (bits : Nat)
  | building
  | inlined
  deriving DecidableEq, Repr

/-- The number that the 64 bits of the index `n` are without a sign. -/
def unsignedIndex (n : Int) : Int := n % 2 ^ 64

/-- The quotient of `a` by `b`, rounded up. -/
def quotientUp (a b : Int) : Int := -((-a).fdiv b)

/-- The bits of the index `n`. -/
def indexBits (n : Int) : BitVec 64 := .ofInt 64 n

/-- The quotient rounded up in steps that wrap at `bits` bits, as the processor computes it: that of the smallest number
by a positive one has the wrong sign. -/
def wrappedQuotientUp (bits : Nat) (a b : Int) : Int :=
  let cut (n : Int) := n.bmod (2 ^ bits)
  if a != 0 && (a > 0) == (b > 0) then cut ((cut (a + if b < 0 then 1 else -1)).tdiv b + 1) else cut (-(cut (-a)).tdiv b)

/-- The quotient rounded up as a function that runs while the program is built has it: 1 more than the one rounded
towards zero when the remainder is positive, which is too much for a negative `b` and too little for two negative numbers. -/
def builtQuotientUp (a b : Int) : Int := a.tdiv b + if a.tmod b > 0 then 1 else 0

/-- The index `n` as one of 32 bits with a sign. -/
def narrowIndex (n : Int) : Int := n.bmod (2 ^ 32)

/-- The result `n` of an operation, if indices of 32 bits, which give `m`, have the same lowest 32 bits. -/
def agreedResult? (n m : Option Int) : Option Int := do
  let n ← n
  if (n - (← m)) % 2 ^ 32 == 0 then some n else none

/-- The result of the division `divide` on `a` and `b` with their signs, if indices of 32 bits agree on it. -/
def agreedDivision? (divide : Int → Int → Int) (a b : Int) : Option Int :=
  let result (a b : Int) := if b == 0 then none else some (divide a b)
  agreedResult? (result a b) (result (narrowIndex a) (narrowIndex b))

/-- The quotient rounded up in the place of a known call. Two negative numbers stand there without their signs, unless the
first is the smallest index. -/
def inlinedQuotientUp? (a b : Int) : Option Int :=
  if a < 0 && b < 0 && a != -2 ^ 63 then agreedDivision? quotientUp (-a) (-b) else agreedDivision? quotientUp a b

/-- `a` divided by `b` in one of the ways `ways`: signed, signed and rounded down or up, and
the same without signs, each with its result where `b` is not zero. In a running program the
smallest index has no quotient by -1, and `near` says which numbers next to the ends have none either. -/
def dividedIndex (phase : IndexPhase) (a b : Int) (result : Int) (near : Int → Bool := fun _ => false) : Option Int :=
  if b == 0 || phase == .running && b == -1 && (a == -2 ^ 63 || near a) then none else some result

/-- `a` shifted by `b` places, which is `past` if they are not 0 to 63, where that has a result. -/
def shiftedIndex (phase : IndexPhase) (b : Int) (result : Nat → Int) (past : Option Int) : Option Int :=
  if 0 ≤ b && b < 64 then some (result b.toNat) else if phase == .running then none else past

/-- The result of the operation `op` on `a` and `b`, before it is cut to 64 bits. -/
def indexResult (phase : IndexPhase) (op : Name) (a b : Int) : Option Int :=
  -- A function of the compiler's own divides as if all numbers had signs.
  let plain (n : Int) := if phase == .inlined then n else unsignedIndex n
  let (m, n) := (plain a, plain b)
  match op with
  | "add" => some (a + b)
  | "sub" => some (a - b)
  | "mul" => some (a * b)
  | "divs" => dividedIndex phase a b (a.tdiv b)
  | "rems" => if phase == .inlined then agreedDivision? Int.tmod a b else dividedIndex phase a b (a.tmod b)
  | "floordivs" => if phase == .building then agreedDivision? Int.fdiv a b else dividedIndex phase a b (a.fdiv b) (· == 1 - 2 ^ 63)
  | "ceildivs" => match phase with
    | .running => dividedIndex phase a b (wrappedQuotientUp 64 a b) (· == 2 ^ 63 - 1)
    | .folded bits => dividedIndex phase a b (wrappedQuotientUp bits a b)
    | .building => dividedIndex phase a b (builtQuotientUp a b)
    | .inlined => inlinedQuotientUp? a b
  | "divu" => if n == 0 then none else some (m.tdiv n)
  | "remu" => if phase == .inlined then agreedDivision? Int.tmod a b else if n == 0 then none else some (m.tmod n)
  | "ceildivu" => if phase == .inlined then inlinedQuotientUp? a b else if n == 0 then none else some (quotientUp m n)
  | "maxs" => some (max a b)
  | "mins" => some (min a b)
  | "maxu" => some (if unsignedIndex a < unsignedIndex b then b else a)
  | "minu" => some (if unsignedIndex a < unsignedIndex b then a else b)
  | "and" => some (indexBits a &&& indexBits b).toInt
  | "or" => some (indexBits a ||| indexBits b).toInt
  | "xor" => some (indexBits a ^^^ indexBits b).toInt
  | "shl" => shiftedIndex phase b (fun k => a * 2 ^ k) (some 0)
  | "shrs" => shiftedIndex phase b (fun k => a >>> k) (if phase == .inlined then none else some (if a < 0 then -1 else 0))
  | "shru" => shiftedIndex phase b (fun k => unsignedIndex a >>> k) (some 0)
  | _ => none

/-- The operations that take two indices. -/
def indexOperations : List Name :=
  ["add", "sub", "mul", "divs", "divu", "rems", "remu", "floordivs", "ceildivs", "ceildivu", "maxs", "maxu",
   "mins", "minu", "and", "or", "xor", "shl", "shrs", "shru"]

/-- The functions that give their one operand, an index that the compiler knows: one that it folds where it is written, and
one that is no constant for the rest of the text. -/
def foldedOperation : Name := "folded"

@[inherit_doc foldedOperation]
def keptOperation : Name := "kept"

/-- The operation without a result that stands for one that is known to have none, on the same operands. -/
def failedOperation : Name := "failed"

/-- How many operands the operation `op` takes, if there is one of that name:
`constant` gives an index that is written, and `sizeof` the number of its bits. -/
def indexOperands? (op : Name) : Option Nat :=
  if op == "constant" || op == "sizeof" then some 0 else if indexOperations.contains op || op == failedOperation then some 2 else none

/-- The operations that a function with `@always_inline("builtin")` may have. -/
def evaluatedOperations : List Name :=
  ["add", "sub", "mul", "divs", "divu", "rems", "remu", "floordivs", "ceildivs", "ceildivu", "and", "or", "xor",
   "shl", "shrs", foldedOperation, keptOperation, failedOperation]

/-- The start of what a run says that reaches an operation where it has no result. -/
def noIndexReport : String := "no result of the operation index."

/-- What a run says that reaches the operation `op` where it has no result. -/
def noIndexResult (op : Name) : String := noIndexReport ++ op

end MojoGrimoire.Core
