import MojoGrimoire.Check.Instantiate

/-!
Tests of a free function's signature resolving a struct whose declaration a
list or an array of it reaches, at the function's place among the
declarations. Each is written in Mojo in its comment. The error comes from
the type phase, so it is the first one the program reports.
-/

namespace MojoGrimoireTest.Check

open MojoGrimoire.Core MojoGrimoire.Check

private def verdict (p : Program) : Option Rejection :=
  match checkProgram p with
  | .ok () => none
  | .error r => some r

private def main : FunDecl := ⟨"main", [], .noneType, [], none, false⟩

/-- A program whose source order is the function `g`, then the structs, then
`main`: the functions come before the structs they resolve. -/
private def program (funs : List FunDecl) (structs : List StructDecl) : Program :=
  { structs := structs, funs := funs ++ [main],
    order := [.func 0] ++
      ((List.range structs.length).zip structs).map
        (fun (j, sd) => .struct j ((List.range sd.fields.length).map Member.field)) ++
      [.func 1] }

private def body : List Stmt := [.decl "b" .bool (some (.int 5))]

private def param (x : Name) (t : Ty) : Param := ⟨.read, x, t⟩

/-- `struct Pair(Movable): var halves: Array[Pair, 2]` -/
private def pair : StructDecl :=
  ⟨"Pair", [("halves", .array (.struct "Pair") 2)], .none, true, none, none, [], [], false, [], false, [], false, [], []⟩

/-- `struct B(Movable): var x: Nope` -/
private def b : StructDecl :=
  ⟨"B", [("x", .struct "Nope")], .none, true, none, none, [], [], false, [], false, [], false, [], []⟩

/-- `struct A(Movable): var bs: Array[B, 1]` -/
private def a : StructDecl :=
  ⟨"A", [("bs", .array (.struct "B") 1)], .none, true, none, none, [], [], false, [], false, [], false, [], []⟩

/-- `struct B2(Movable): var a: Array[A, 1]` -/
private def b2 : StructDecl :=
  ⟨"B", [("a", .array (.struct "A") 1)], .none, true, none, none, [], [], false, [], false, [], false, [], []⟩

private def gParams (ps : List Param) (result : Ty := .noneType) : FunDecl :=
  ⟨"g", ps, result, body, none, false⟩

-- `def g(x: Array[Pair, 1])` with `var b: Bool = 5`, then `Pair`.
#guard verdict (program [gParams [param "x" (.array (.struct "Pair") 1)]] [pair]) ==
  some ⟨"Pair", .recursiveStruct "Pair"⟩
-- `def g(x: List[Pair])`, the same.
#guard verdict (program [gParams [param "x" (.list (.struct "Pair"))]] [pair]) ==
  some ⟨"Pair", .recursiveStruct "Pair"⟩
-- `def g(x: Array[Array[Pair, 1], 1])`, the same.
#guard verdict (program [gParams [param "x" (.array (.array (.struct "Pair") 1) 1)]] [pair]) ==
  some ⟨"Pair", .recursiveStruct "Pair"⟩
-- `def g() -> Array[Pair, 1]`, the same.
#guard verdict (program [gParams [] (.array (.struct "Pair") 1)] [pair]) ==
  some ⟨"Pair", .recursiveStruct "Pair"⟩
-- `def g(x: Array[B, 1])`, then `B`, whose field names no declaration.
#guard verdict (program [gParams [param "x" (.array (.struct "B") 1)]] [b]) ==
  some ⟨"B", .unknownVariable "Nope"⟩
-- `def g(x: Array[A, 1])`, `A`'s field reaching `B` early.
#guard verdict (program [gParams [param "x" (.array (.struct "A") 1)]] [a, b]) ==
  some ⟨"B", .unknownVariable "Nope"⟩
-- `def g(y: Array[B, 1], x: Array[Pair, 1])`: the first parameter's struct.
#guard verdict (program [gParams [param "y" (.array (.struct "B") 1),
  param "x" (.array (.struct "Pair") 1)]] [b, pair]) ==
  some ⟨"B", .unknownVariable "Nope"⟩
-- `def g(x: Array[B, 1]) -> Array[Pair, 1]`: the parameters come first.
#guard verdict (program [gParams [param "x" (.array (.struct "B") 1)]
  (.array (.struct "Pair") 1)] [b, pair]) ==
  some ⟨"B", .unknownVariable "Nope"⟩
-- `def g(x: Array[A, 1])` with `A: Array[B, 1]` and `B: Array[A, 1]`.
#guard verdict (program [gParams [param "x" (.array (.struct "A") 1)]] [a, b2]) ==
  some ⟨"B", .recursiveStruct "B"⟩
-- `def g(x: Pair)`: a parameter of the struct's own type resolves nothing.
#guard verdict (program [gParams [param "x" (.struct "Pair")]] [pair]) ==
  some ⟨"g", .typeMismatch .bool .int⟩
-- `def g() -> Pair`: nor a result of it.
#guard verdict (program [gParams [] (.struct "Pair")] [pair]) ==
  some ⟨"g", .typeMismatch .bool .int⟩
-- `def g()` with `var x: Array[Pair, 1]` in its body: nor a body.
#guard verdict (program [⟨"g", [], .noneType,
  [.decl "x" (.array (.struct "Pair") 1) none] ++ body, none, false⟩] [pair]) ==
  some ⟨"g", .typeMismatch .bool .int⟩
-- `def main(x: Array[Pair, 1])`: the signature resolves before its shape.
#guard verdict (program [⟨"main", [param "x" (.array (.struct "Pair") 1)], .noneType,
  [], none, false⟩] [pair]) ==
  some ⟨"Pair", .recursiveStruct "Pair"⟩
-- `def g(deinit x: Array[Pair, 1])`: the convention comes first.
#guard verdict (program [⟨"g", [⟨.deinit, "x", .array (.struct "Pair") 1⟩], .noneType,
  body, none, false⟩] [pair]) ==
  some ⟨"g", .invalidConvention "g"⟩

-- `def g(mut x: List[Pair])`: a `mut` parameter resolves nothing through
-- one list.
#guard verdict (program [gParams [⟨.mutable, "x", .list (.struct "Pair")⟩]] [pair]) ==
  some ⟨"g", .typeMismatch .bool .int⟩
-- `def g(var x: Array[Pair, 1])`: nor a `var` one.
#guard verdict (program [gParams [⟨.owned, "x", .array (.struct "Pair") 1⟩]] [pair]) ==
  some ⟨"g", .typeMismatch .bool .int⟩
-- `def g(ref x: List[Pair])`: nor a `ref` one.
#guard verdict (program [gParams [⟨.ref, "x", .list (.struct "Pair")⟩]] [pair]) ==
  some ⟨"g", .typeMismatch .bool .int⟩
-- `def g(var x: List[B])`: `B`'s unknown field is not reached either.
#guard verdict (program [gParams [⟨.owned, "x", .list (.struct "B")⟩]] [b]) ==
  some ⟨"g", .typeMismatch .bool .int⟩
-- `def g(mut x: List[List[Pair]])`: through a list of lists it resolves.
#guard verdict (program [gParams [⟨.mutable, "x", .list (.list (.struct "Pair"))⟩]] [pair]) ==
  some ⟨"Pair", .recursiveStruct "Pair"⟩
-- `def g(var x: Array[Array[Pair, 1], 1])`, the same.
#guard verdict (program [gParams [⟨.owned, "x", .array (.array (.struct "Pair") 1) 1⟩]] [pair]) ==
  some ⟨"Pair", .recursiveStruct "Pair"⟩
-- `def g(ref x: List[Array[Pair, 1]])`, the same.
#guard verdict (program [gParams [⟨.ref, "x", .list (.array (.struct "Pair") 1)⟩]] [pair]) ==
  some ⟨"Pair", .recursiveStruct "Pair"⟩
-- `def g(mut x: List[Nope])`: the unknown type is the error at `g` still.
#guard verdict (program [gParams [⟨.mutable, "x", .list (.struct "Nope")⟩]] []) ==
  some ⟨"g", .unknownVariable "Nope"⟩
-- `def g(mut y: List[Pair], x: Array[Pair, 1])`: the second resolves it.
#guard verdict (program [gParams [⟨.mutable, "y", .list (.struct "Pair")⟩,
  param "x" (.array (.struct "Pair") 1)]] [pair]) ==
  some ⟨"Pair", .recursiveStruct "Pair"⟩
-- `def g(mut y: List[Pair]) -> Array[Pair, 1]`: the result resolves it.
#guard verdict (program [gParams [⟨.mutable, "y", .list (.struct "Pair")⟩]
  (.array (.struct "Pair") 1)] [pair]) ==
  some ⟨"Pair", .recursiveStruct "Pair"⟩
-- `def g(out x: List[Pair])`: an `out` parameter resolves it.
#guard verdict (program [gParams [⟨.out, "x", .list (.struct "Pair")⟩]] [pair]) ==
  some ⟨"Pair", .recursiveStruct "Pair"⟩

-- `def g(deinit x: Nope)`: a parameter's type comes before its convention.
#guard verdict (program [gParams [⟨.deinit, "x", .struct "Nope"⟩]] []) ==
  some ⟨"g", .unknownVariable "Nope"⟩
-- `def main(deinit x: Nope)`: and so for `main`.
#guard verdict (program [⟨"main", [⟨.deinit, "x", .struct "Nope"⟩], .noneType, [], none, false⟩] []) ==
  some ⟨"main", .unknownVariable "Nope"⟩
-- `def g(x: List[Pair], deinit y: Int)`: a parameter's struct comes before
-- a later parameter's convention.
#guard verdict (program [gParams [param "x" (.list (.struct "Pair")),
  ⟨.deinit, "y", .int⟩]] [pair]) ==
  some ⟨"Pair", .recursiveStruct "Pair"⟩
-- `def g(x: Int, deinit x: Int)`: a convention comes before the repeated name.
#guard verdict (program [gParams [param "x" .int, ⟨.deinit, "x", .int⟩]] []) ==
  some ⟨"g", .invalidConvention "g"⟩
-- `def g(x: Int, x: List[Pair])`: a parameter's struct comes before its
-- repeated name.
#guard verdict (program [gParams [param "x" .int, param "x" (.list (.struct "Pair"))]] [pair]) ==
  some ⟨"Pair", .recursiveStruct "Pair"⟩
-- `def g(x: Int, x: Int, y: Nope)`: a repeated name comes before a later
-- parameter's type.
#guard verdict (program [gParams [param "x" .int, param "x" .int, param "y" (.struct "Nope")]] []) ==
  some ⟨"g", .duplicate "x"⟩
-- `def g(x: Int, x: Int) -> List[Pair]`: and before the result's struct.
#guard verdict (program [gParams [param "x" .int, param "x" .int] (.list (.struct "Pair"))] [pair]) ==
  some ⟨"g", .duplicate "x"⟩
-- `def g(out a: Int, out b: Nope)`: two `out` parameters come first.
#guard verdict (program [gParams [⟨.out, "a", .int⟩, ⟨.out, "b", .struct "Nope"⟩]] []) ==
  some ⟨"g", .invalidConvention "g"⟩

end MojoGrimoireTest.Check
