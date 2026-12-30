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

-- The type is a name, unless the program gives the word to something else.
#guard written [.ident "__mlir_type", .sym ".", .ident "index", .newline] == [.ident machineIndexName, .newline]
#guard
  let own : List Tok := [.ident "var", .ident "__mlir_type", .sym "=", .ident "x", .newline, .ident "__mlir_type", .sym ".", .ident "index"]
  written (.indent 4 :: own) == .indent 4 :: own
-- The comparisons are outside the subset.
#guard (withInlineMlir (tokens [.ident "__mlir_op", .sym ".", .ident "index.cmp", .sym "(", .sym ")"])).2.isSome

end MojoGrimoireTest.Parse.InlineMlirText
