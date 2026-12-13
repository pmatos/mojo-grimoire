import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
The declared result of `__mlir_i1__` (#1172). The pin requires the MLIR
type even on an unused method. It checks the signature when first
resolved, before the call arguments or the method body.
-/

namespace MojoGrimoireTest.Parse.MlirResult

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

private def name := "__mlir_i1__"

private def method (args := "self") (result := "") (body := "pass") (m := name) :=
  [s!"    def {m}({args}){result}:", "        " ++ body]

private def runLines (methods : List String) (stmt := "print(1)") : Option Outcome :=
  let lines := ["@fieldwise_init", "struct T(Copyable):", "    var n: Int"] ++ methods ++
    ["def main():", "    var x = T(1)", "    " ++ stmt]
  (parseSubset ("\n".intercalate lines)).toOption.map (run · 100000)

private def rejected (e : CheckError) (methods : List String) (stmt := "print(1)") : Bool :=
  match runLines methods stmt with
  | some (.rejected r) => r.error == e
  | _ => false

private def bad := CheckError.invalidReturn name
private def count := CheckError.arityMismatch name 1 2
private def plain := method "self"
private def two := method "self, x: Int" " -> Bool" "return True"

#guard rejected bad plain
#guard rejected bad (method "self" " -> Bool" "return True")
#guard rejected bad (method "self" " -> Int" "return 1")
#guard rejected bad (method "self" " -> None" "return None")
#guard rejected bad (method "self" " -> ref [self] Int" "return self.n")
#guard rejected bad (method "self, out x: Int" "" "x = 0")
#guard rejected bad (method "out self, x: T" "" "self = T(0)")
#guard rejected bad (method "self" " -> Bool" "return 1")

-- Type and receiver errors come first, then the operand count.
#guard rejected (.unknownVariable "Unknown") (method "self" " -> Unknown")
#guard rejected (.invalidSelf name) (method "x: Int")
#guard rejected count two
#guard rejected count (method "self, x: Int, out y: Int" "" "y = 0")

-- Lookup beats an argument's error. An earlier unrelated use and the
-- receiver of a method call keep their own error.
#guard rejected bad plain "x.__mlir_i1__(unknown)"
#guard rejected bad plain "T.__mlir_i1__(x, unknown)"
#guard rejected (.unknownVariable "unknown") plain "print(unknown)"
#guard rejected (.unknownVariable "unknown") plain "unknown.__mlir_i1__()"

-- The first signature fails before the next can redefine or overload it.
#guard rejected bad (plain ++ plain)
#guard rejected bad (plain ++ two) "x.__mlir_i1__(unknown)"
#guard rejected count (two ++ plain)
#guard rejected bad (plain ++ method "self, x: Unknown")

#guard runLines (method "self" "" "pass" "__mlir_bool__") == some (.finished ["1"])
#guard runLines (method "self" " -> Bool" "return True" "__bool__") == some (.finished ["1"])

end MojoGrimoireTest.Parse.MlirResult
