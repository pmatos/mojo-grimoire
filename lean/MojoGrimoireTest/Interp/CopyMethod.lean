import MojoGrimoire.Interp.Run
import MojoGrimoire.Check.Elaboration
import MojoGrimoire.Elab.Source

/-!
Run both core spellings of a built-in copy. An ordinary parsed copy uses
`Expr.copy`, while a caller building source terms may supply a method call.
-/

namespace MojoGrimoireTest.Interp.CopyMethod

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Elab MojoGrimoire.Interp

private def program (body : List Stmt) (structs : List StructDecl := []) : Program :=
  { structs, funs := [⟨"main", [], .noneType, body, none, false⟩] }

private def listCopy (copy : Expr) : Program :=
  let ty := Ty.list .int
  program [.decl "xs" ty (some (.list ty [.int 1])),
    .decl "ys" ty (some copy), .assign (.index (.var "ys") (.int 0)) (.int 2),
    .print [.place (.index (.var "xs") (.int 0)), .place (.index (.var "ys") (.int 0))]]

private def checkedRun (p : Program) (fuel : Nat := 1000) : Option Outcome := do
  let source ← SourceProgram.ofCore? p
  let elaborated ← (checkSource source).toOption
  pure (runMain elaborated.core fuel)

-- The method form is accepted as source, and the copy owns a separate list.
#guard (SourceProgram.ofCore? (listCopy (.method (.var "xs") "copy" []))).isSome
#guard (checkProgram (listCopy (.method (.var "xs") "copy" []))).isOk
#guard checkedRun (listCopy (.copy (.var "xs"))) == some (.finished ["1 2"])
#guard checkedRun (listCopy (.method (.var "xs") "copy" [])) == some (.finished ["1 2"])

-- Printing evaluates the copy as an operand of the print statement.
private def scalarCopy : Program :=
  program [.decl "i" .int (some (.int 3)), .decl "b" .bool (some (.bool true)),
    .print [.method (.var "i") "copy" [], .method (.var "b") "copy" []]]
#guard checkedRun scalarCopy == some (.finished ["3 True"])

private def arrayCopy : Program :=
  let ty := Ty.array .int 2
  program [.decl "a" ty (some (.list ty [.int 4, .int 5])),
    .decl "b" ty (some (.method (.var "a") "copy" [])),
    .print [.place (.index (.var "b") (.int 0))]]
#guard checkedRun arrayCopy == some (.finished ["4"])

private def structCopy (methods : List FunDecl) (result : Stmt) : Program :=
  let ty := Ty.struct "Record"
  let sd : StructDecl := ⟨"Record", [("value", .int)], .explicit, true, none, none, methods, [], false, [], false, [], false, [], []⟩
  program [.decl "item" ty (some (.call "Record" [.int 6])), result] [sd]

#guard checkedRun (structCopy []
    (.print [.place (.field (.var "item") "value"),
      .call "len" [.list (.list (.struct "Record")) [.method (.var "item") "copy" []]]])) ==
  some (.finished ["6 1"])

-- A declared method is a call and returns its declared value.
#guard checkedRun (structCopy
    [⟨"copy", [⟨.read, "self", .struct "Record"⟩], .int, [.ret (some (.int 9))], none, false⟩]
    (.print [.method (.var "item") "copy" []])) == some (.finished ["9"])

-- A release after a copy ends the receiver once the value is read.
private def wrappedCopy (copy : Expr) : Program :=
  let ty := Ty.list .int
  program [.decl "xs" ty (some (.list ty [.int 1])),
    .decl "ys" ty (some (.withDrops copy [] [.var "xs"] [])),
    .print [.place (.index (.var "ys") (.int 0))]]

#guard runMain (wrappedCopy (.copy (.var "xs"))) 1000 == .finished ["1"]
#guard runMain (wrappedCopy (.method (.var "xs") "copy" [])) 1000 == .finished ["1"]

-- The spelling spends the same fuel and stack budget as an explicit copy.
#guard (List.range 24).all fun fuel =>
  checkedRun (listCopy (.method (.var "xs") "copy" [])) fuel ==
    checkedRun (listCopy (.copy (.var "xs"))) fuel
#guard (List.range 20).all fun depth =>
  runMain (wrappedCopy (.method (.var "xs") "copy" [])) 1000 depth ==
    runMain (wrappedCopy (.copy (.var "xs"))) 1000 depth

end MojoGrimoireTest.Interp.CopyMethod
