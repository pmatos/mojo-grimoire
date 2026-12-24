import MojoGrimoire.Comptime.Evaluate

/-!
Tests of the part of a program that a compile-time value needs: what its
expression names, through bodies, signatures and fields, and nothing else.
-/

namespace MojoGrimoireTest.Comptime.Needed

open MojoGrimoire.Core MojoGrimoire.Comptime

private def fn (name : String) (body : List Stmt) (result : Ty := .int) : FunDecl :=
  { name, params := [], result, body }

private def struct (name : String) (fields : List (String × Ty)) (methods : List FunDecl) : StructDecl :=
  { name, fields, copying := .none, fieldwiseInit := true, init := none, deinit := none, methods }

private def prog : Program :=
  { structs := [struct "S" [("t", .struct "T")] [fn "m" [.ret (some (.call "h" []))]],
      struct "T" [] [], struct "U" [] [fn "m" []]]
    funs := [fn "f" [.ret (some (.call "g" []))], fn "g" [], fn "h" [], fn "make" [] (.struct "S"),
      fn "main" [.expr (.call "f" [])]] }

private def names (e : Expr) (t : Ty := .int) : List String × List String :=
  let p := neededBy prog t e
  (p.funs.map (·.name), p.structs.map (·.name))

#guard names (.int 1) == ([], [])
#guard names (.call "f" []) == (["f", "g"], [])
-- A result of the type `S` needs its methods, and the types of its fields.
#guard names (.call "make" []) == (["h", "make"], ["S", "T"])
#guard names (.call "S.m" []) == (["h"], ["S", "T"])
-- The expected type counts too.
#guard names (.int 1) (.list (.struct "U")) == ([], ["U"])

end MojoGrimoireTest.Comptime.Needed
