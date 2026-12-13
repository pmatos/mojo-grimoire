import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Free functions with names reserved to operator methods (#1174).
The pinned nightly 1.3.0.dev2026111905 rejects all forty below even
with the right number of operands. Check the source through overload
resolution so an internal name cannot hide the error.
-/

namespace MojoGrimoireTest.Parse.FreeOperator

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

private def verdict (lines : List String) : Option Outcome :=
  (parseSubset ("\n".intercalate lines)).toOption.map (run · 100000)

private def rejects (lines : List String) (m : String) : Bool :=
  match verdict lines with
  | some (.rejected ⟨_, .notAMethod n⟩) => n == m
  | _ => false

private def start := ["def main():", "    print(1)"]

private def reserved (m args : String) : Bool :=
  rejects ([s!"def {m}({args}):", "    pass"] ++ start) m

private def binary (m : String) := reserved m "x: Int, y: Int"

#guard ["__neg__", "__pos__", "__invert__", "__bool__", "__mlir_i1__"].all
  fun m => reserved m "x: Int"
#guard ["__eq__", "__ne__", "__lt__", "__le__", "__gt__", "__ge__", "__contains__",
  "__is__", "__isnot__"].all binary
#guard ["add", "sub", "mul", "matmul", "truediv", "floordiv", "mod", "lshift", "rshift",
  "and", "or", "xor", "pow"].all fun op => binary s!"__{op}__" && binary s!"__r{op}__"
#guard reserved "__pow__" "x: Int, y: Int, z: Int"
#guard reserved "__pow__" "x: Int"
#guard reserved "__add__" ""

-- The name precedes errors in the declaration, including its body.
#guard reserved "__add__" "x: Unknown"
#guard reserved "__truediv__" "deinit x: Int"
#guard reserved "__eq__" "x: Int, x: Int"
#guard rejects (["def __add__(x: Int, y: Int) -> Unknown:", "    pass"] ++ start) "__add__"
#guard rejects (["def __neg__(x: Int) -> ref [unknown] Int:", "    return x"] ++ start) "__neg__"
#guard rejects (["def __contains__(x: Int, y: Int):", "    print(unknown)"] ++ start) "__contains__"

-- A forward call resolves the name before its arguments. An unrelated
-- earlier body keeps its own error.
private def power := ["def __pow__(x: Int):", "    pass"]
private def powers := power ++ ["def __pow__(x: Bool):", "    pass"]
private def before (stmt : String) := ["def main():", "    " ++ stmt]
#guard rejects (before "__pow__(unknown)" ++ power) "__pow__"
#guard verdict (before "print(unknown)" ++ power) ==
  some (.rejected ⟨"main", .unknownVariable "unknown"⟩)
#guard rejects (before "__pow__()" ++ powers) "__pow__"
#guard rejects (before "__pow__(True)" ++ ["    print(unknown)"] ++ powers) "__pow__"

-- Count and result checks on free in-place operators are separate.
#guard ["__await__", "__getitem__", "__len__", "__call__", "__boolish__"].all fun m =>
  verdict ([s!"def {m}(x: Int):", "    pass"] ++ start) == some (.finished ["1"])
#guard ["__iadd__", "__ipow__", "__iand__", "__rcontains__", "__ris__"].all fun m =>
  verdict ([s!"def {m}(x: Int, y: Int):", "    pass"] ++ start) == some (.finished ["1"])

end MojoGrimoireTest.Parse.FreeOperator
