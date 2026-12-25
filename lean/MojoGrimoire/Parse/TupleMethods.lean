import MojoGrimoire.Parse.OptionalTypes

/-!
The methods of the types of tuples (#1332): the comparisons, which go through the
elements in order, and the one that writes a tuple.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The element `k` of the tuple named `x`. -/
def tuplePart (x : Name) (k : Nat) : Expr := .place (.field (.var x) (toString k))

/-- The method `m` of the tuples named `s`, which compares them with
another, with the body `body`. -/
def tupleComparison (s m : Name) (body : List Stmt) : FunDecl :=
  ⟨m, [⟨.read, "self", holderTy s⟩, ⟨.read, "other", holderTy s⟩], .bool, body, none, false⟩

/-- The comparisons of the tuples of `n` elements named `s` for equality:
the elements are compared in order, up to the first that differs. -/
def tupleEquality (s : Name) (n : Nat) : List FunDecl :=
  let test (op : BinOp) (found last : Bool) := (List.range n).map (fun k =>
    Stmt.ifElse (.binary op (tuplePart "self" k) (tuplePart "other" k)) [.ret (some (.bool found))] []) ++
      [.ret (some (.bool last))]
  [tupleComparison s "__eq__" (test .ne false true), tupleComparison s "__ne__" (test .ne true false)]

/-- The ordering of the tuples of `n` elements named `s`: the first
elements that differ decide. -/
def tupleOrder (s : Name) (n : Nat) : List FunDecl :=
  let order (m : Name) (op : BinOp) (equal : Bool) := tupleComparison s m <|
    (List.range n).flatMap (fun k =>
      [Stmt.ifElse (.binary op (tuplePart "self" k) (tuplePart "other" k)) [.ret (some (.bool true))] [],
       .ifElse (.binary op (tuplePart "other" k) (tuplePart "self" k)) [.ret (some (.bool false))] []]) ++
      [.ret (some (.bool equal))]
  [order "__lt__" .lt false, order "__le__" .lt true, order "__gt__" .gt false, order "__ge__" .gt true]

/-- The method that writes a tuple of `n` elements, whose type is named
`s`: `(1, True)`, `(7,)` or `()`. -/
def tupleWriter (s : Name) (n : Nat) : FunDecl :=
  let parts := (List.range n).flatMap fun k =>
    (if k == 0 then [] else [Expr.str ", "]) ++ [tuplePart "self" k]
  let parts := .str "(" :: .str "" :: parts ++ .str "" :: (if n == 1 then [.str ","] else []) ++ [.str ")"]
  ⟨"write_to", [⟨.read, "self", holderTy s⟩, ⟨.mutable, "writer", .struct writerName⟩], .noneType,
    writeParts parts, none, false⟩

end MojoGrimoire.Parse
