import MojoGrimoire.Core.FoldedIndices

/-!
Operations on indices in the place of a call that is known (#2505), of a function that the compiler evaluates itself
(`MojoGrimoire.Comptime.evaluatedIn`). A sum, a difference and a product stand as that of numbers, so
`f(n)` and `n + n` are one value when `f(n)` returns the `index.add` of `n` and `n`.
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core

/-- The number of the index `e`. -/
def indexNumber (e : Expr) : Expr :=
  match e with
  | .call f [a] => if f == machineIndexName then a else .call indexValueName [e]
  | e => .call indexValueName [e]

/-- The operation `op` on the numbers `a` and `b`, in the place of a call that is known. One without a result fails where
it is used. -/
def knownOperation (op : String) (a b : Expr) : Expr :=
  match writtenSum? a, writtenSum? b with
  | some m, some n => (indexResult .inlined op (wrap m) (wrap n)).elim (.call (mlirInlined failedOperation) [a, b]) (.int <| wrap ·)
  | _, _ => match op with
    | "add" => .binary .add a b
    | "sub" => .binary .sub a b
    | "mul" => .binary .mul a b
    | op => .call (mlirInlined op) [a, b]

/-- The value of the call `f(args)` of a function of inline MLIR in the body of an evaluated function, where `value`
gives that of an expression. -/
def knownMlir? (value : Expr → Option Expr) (f : Name) (args : List Expr) : Option Expr := do
  if f == machineIndexName then return .call f args
  if f == mlirValueOf then return indexNumber (← value (← args.head?))
  let op := (← (← mlirCallee? f).dropPrefix? "index.").toString
  -- What the function writes of constants is computed as anywhere, but for a division.
  if op == "ceildivs" || !evaluatedOperations.contains op then
    if let some (n, _) := foldedIndex? 100 (.call f args) then return indexConstant n
  if op == "constant" then
    let .call _ [v] ← args.find? (attributeOf? · == some "value") | none
    return ← value v
  let [a, b] := args.filter fun a => (attributeOf? a).isNone | none
  pure (.call machineIndexName [knownOperation op (indexNumber (← value a)) (indexNumber (← value b))])

end MojoGrimoire.Comptime
