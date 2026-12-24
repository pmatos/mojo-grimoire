import MojoGrimoire.Check.Quick.Callees
import MojoGrimoire.Check.Quick.Overloads

/-!
Guards for the tables of a program's names (`MojoGrimoire.Core.Index`). The
theorems of `MojoGrimoire.Core.Quick.Lookup` say that a lookup gives what a
search gives; the guards run both. They also run lookups in a
program that carries the tables of another one.
-/

namespace MojoGrimoireTest

open MojoGrimoire.Core MojoGrimoire.Check

private def fn (name : Name) (result : Ty) : FunDecl :=
  { name := name, params := [], result := result, body := [.pass] }

private def pair (name : Name) (methods : List FunDecl) : StructDecl :=
  { name := name, fields := [("n", .int)], copying := .none, fieldwiseInit := false, init := none
    deinit := none, methods := methods }

/-- Two functions and two structs that share a name with an earlier one. -/
private def doubled : Program :=
  { structs := [pair "P" [fn "get" .int], pair "Q" [], pair "P" []]
    funs := [fn "main" .noneType, fn "f" .int, fn "f" .bool] }

/-- What the lookups of `prog` give for the name `n`. -/
private def found (prog : Program) (n : Name) :
    Option Ty × Option Nat × Option (Name × Name × Bool) × Option Ty :=
  ((findFun prog n).map (·.result), (findStruct prog n).map (·.methods.length), methodNamed prog n,
    (findCallee prog n).map (·.result))

private def names : List Name := ["main", "f", "P", "Q", methodCallee "P" "get", methodCallee "Q" "get", "absent"]

-- The tables give the first declaration of a name, as a search does.
#guard names.map (found doubled.withTables) == names.map (found doubled)
#guard (found doubled.withTables "f").1 == some .int
#guard repeats doubled.withTables "f" && !repeats doubled.withTables "main" && !repeats doubled.withTables "absent"
#guard (found doubled.withTables "P").2.1 == some 1
#guard (found doubled.withTables (methodCallee "P" "get")).2.2.2 == some .int

-- A program changed after its tables were made is searched itself.
private def changed : Program :=
  { doubled.withTables with
    funs := [fn "f" .bool, fn "g" .int]
    structs := [pair "Q" [fn "get" .bool]] }

#guard names.map (found changed) == names.map (found { changed with index := .mk none })
#guard (found changed "f").1 == some .bool
#guard (found changed "g").1 == some .int
#guard (found changed "P").2.1 == none
#guard (found changed (methodCallee "Q" "get")).2.2.2 == some .bool

-- Tables made of equal lists that are other objects hold as well.
#guard (found { doubled.withTables with funs := doubled.funs.map id } "f").1 == some .int

end MojoGrimoireTest
