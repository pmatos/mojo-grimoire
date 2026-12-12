import MojoGrimoire.Check.Instantiate

namespace MojoGrimoireTest.Check

open MojoGrimoire.Core MojoGrimoire.Check

private def place (x : Name) : Place := .var x

private def verdict (p : Program) : Option CheckError :=
  match checkProgram p with
  | .ok () => none
  | .error r => some r.error

private def program (body : List Stmt) (funs : List FunDecl) : Program :=
  { structs := [], funs := funs ++ [⟨"main", [], .noneType, body, none, false⟩] }

private def boolArg : FunDecl :=
  ⟨"f", [⟨.read, "b", .bool⟩], .noneType, [], none, false⟩

private def boolPair : FunDecl :=
  ⟨"f", [⟨.read, "a", .bool⟩, ⟨.read, "b", .bool⟩], .noneType, [], none, false⟩

private def emptyLiteral : Expr := .list .unknown []

private def unknownPlace : Expr := .place (place "zz")

private def uninitializedPlace : Expr := .place (place "b")

#guard verdict (program [.expr (.call "f" [emptyLiteral])] [boolArg]) ==
  some (.typeMismatch .bool .unknown)
#guard verdict (program [.expr (.call "f" [unknownPlace, emptyLiteral])] [boolPair]) ==
  some (.unknownVariable "zz")
#guard verdict (program [.expr (.call "f" [emptyLiteral, unknownPlace])] [boolPair]) ==
  some (.unknownVariable "zz")
#guard verdict (program [.decl "b" .bool none,
  .expr (.call "f" [uninitializedPlace, emptyLiteral])] [boolPair]) ==
  some (.typeMismatch .bool .unknown)
#guard verdict (program [.decl "b" .bool none,
  .expr (.call "f" [emptyLiteral, uninitializedPlace])] [boolPair]) ==
  some (.typeMismatch .bool .unknown)

end MojoGrimoireTest.Check
