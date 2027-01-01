import MojoGrimoire.Parse.InlineMlir

/-!
Tests of the texts and the forms of inline MLIR (#2505), as `tests/sweep/inline-mlir/` and
`tests/sweep/mlir-edges/` record them.
-/

namespace MojoGrimoireTest.Parse.InlineMlirText

open MojoGrimoire.Core MojoGrimoire.Parse

#guard ["3:index", "  -4 : index", "0x1F:index", "007:index", "3 : index, 4"].map mlirAttribute ==
  [.index (some 3), .index (some (-4)), .index (some 31), .index (some 7), .index (some 3)]
-- What fits no 64 bits, minus zero, and a word that goes on.
#guard ["9223372036854775808:index", "-0:index", "3:index32", "x"].all (mlirAttribute · == .malformed)
-- A number without a type is no index, and neither is the start of `1_000:index`.
#guard ["3", "1_000:index", "3:i32", "true"].all (mlirAttribute · == .other)
#guard mlirAttribute "{value = 3 : index}" == .entries [("value", some 3)]
#guard ["#x<y>", "[1, 2]", "dense<1>"].all (mlirAttribute · == .outside)

#guard ["index", "index  // a comment"].map mlirType == [.index none, .index none]
#guard ["i32", "none"].all (mlirType · == .other)
#guard [" index", "index x", "Index"].all (mlirType · == .malformed)

#guard mlirOperation "index.add %{x}, %{y}".toList == some { name := "index.add", operands := ["x", "y"] }
#guard mlirOperation "index.constant 3".toList == some { name := "index.constant", properties := [("value", some 3)] }
#guard mlirOperation "\"index.add\"(%{x}, %{y}) : (index, index) -> index".toList ==
  some { name := "index.add", operands := ["x", "y"] }
#guard mlirOperation "index.add %{x} %{y}".toList == none

private def tokens (words : List Tok) : List Token := words.map (⟨·, 1⟩)

private def written (words : List Tok) : List Tok := (withInlineMlir (tokens words)).1.map (·.tok)

private def typed (line : List Tok) : List Tok :=
  [.ident "def", .ident "f", .sym "(", .ident "__mlir_type", .sym ":", .ident "Int", .sym ")", .sym ":", .newline, .indent 4] ++ line ++ [.newline, .dedent]
private def named : List Tok := [.ident "__mlir_type", .sym ".", .ident "index"]

-- The type is a name, unless the program gives the word to something else.
#guard written [.ident "__mlir_type", .sym ".", .ident "index", .newline] == [.ident machineIndexName, .newline]
#guard
  let line : List Tok := [.ident "var", .ident "__mlir_type", .sym "=", .ident "x", .newline] ++ named
  let own : List Tok := [.ident "def", .ident "f", .sym "(", .sym ")", .sym ":", .newline, .indent 4] ++ line ++ [.newline, .dedent]
  written own == own
-- A member, an argument and a parameter may have the name, which then hides the word in its own function alone.
#guard
  let member : List Tok := [.ident "x", .sym ".", .ident "__mlir_op", .sym "(", .ident "__mlir_attr", .sym "=", .int 3, .sym ")"]
  written member == member
#guard written (typed named ++ named) == typed named ++ [.ident machineIndexName]
-- A name holds in its block, so the word has its own meaning again after the loop; the targets of an assignment are names too.
#guard
  let loop : List Tok := [.ident "for", .ident "__mlir_type", .ident "in", .ident "xs", .sym ":", .newline, .indent 4] ++ named ++ [.newline, .dedent]
  written (loop ++ named) == loop ++ [.ident machineIndexName]
-- What stands after the `:` of a loop is a block too.
#guard
  let loop : List Tok := [.ident "for", .ident "i", .ident "in", .ident "xs", .sym ":", .ident "var", .ident "__mlir_type", .sym "=", .ident "i", .newline]
  written (loop ++ named) == loop ++ [.ident machineIndexName]
#guard
  let line : List Tok := [.ident "var", .ident "a", .sym ",", .ident "__mlir_type", .sym "=", .ident "x", .newline] ++ named
  written line == line
-- `mlir_value` is a name like any other here, whatever stands before it.
#guard
  let call : List Tok := [.ident "Int", .sym "(", .ident "mlir_value", .sym "=", .int 3, .sym ")"]
  written call == call
-- The comparisons are outside the subset.
#guard (withInlineMlir (tokens [.ident "__mlir_op", .sym ".", .ident "index.cmp", .sym "(", .sym ")"])).2.isSome

end MojoGrimoireTest.Parse.InlineMlirText
