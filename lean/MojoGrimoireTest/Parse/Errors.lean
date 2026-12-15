import MojoGrimoire.Core.Source
import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run
import MojoGrimoire.Print.Source

/-! Error handling and the effect of a resolved call (#974). -/

namespace MojoGrimoireTest.Parse.Errors

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

private def outcome (source : List String) : Option Outcome := do
  let text := "\n".intercalate source
  let raw ← (parseRaw text).toOption
  guard raw.roundTrips
  let prog ← (parseSubset text).toOption
  guard (SourceProgram.ofCore? prog).isSome
  pure (run prog 10000)

private def main (body : List String) (raises := false) : Option Outcome :=
  outcome (["def boom(n: Int) raises -> Int:", "    if n == 0: raise Error(\"empty\")",
    "    return n", if raises then "def main() raises:" else "def main():"] ++
    body.map ("    " ++ ·))

#guard main ["print(boom(True))"] == some (.rejected ⟨"main", .typeMismatch .int .bool⟩)
#guard main ["var x: Bool = boom(1)"] == some (.rejected ⟨"main", .raisingCall⟩)
#guard main ["raise Error(\"bad\")"] == some (.rejected ⟨"main", .raisingCall⟩)
#guard main ["raise"] true == some (.rejected ⟨"main", .raisingCall⟩)
#guard main ["try: print(boom(0))", "finally: print(2)"] ==
  some (.rejected ⟨"main", .raisingCall⟩)
#guard main ["print(1)", "print(boom(0))"] true == some (.failed (.raised "empty") ["1"])
#guard main ["try: print(boom(1))", "except: print(2)", "else: print(3)", "finally: print(4)"] ==
  some (.finished ["1", "3", "4"])
#guard main ["try:", "    try: print(boom(0))", "    except e:", "        print(e)",
  "        raise", "    finally: print(3)", "except e: print(e)"] ==
  some (.finished ["empty", "3", "empty"])
#guard main ["try: raise 42", "except e: print(e)", "print(e)"] ==
  some (.rejected ⟨"main", .unknownVariable "e"⟩)
#guard main ["var g = boom", "try: print(g(0))", "except e: print(e)"] ==
  some (.finished ["empty"])
#guard main ["var xs: List[Int] = []", "try: print(xs.pop())", "except: print(1)"] ==
  some (.failed .indexOutOfBounds [])
#guard main ["for i in range(3):", "    try:", "        if i == 0: continue",
  "        if i == 1: raise \"item\"", "        break", "    except e: print(e)",
  "    finally: print(i)"] == some (.finished ["0", "item", "1", "2"])
#guard outcome ["def f() raises -> Int:", "    try: return 7", "    finally: print(4)",
  "def main() raises:", "    print(f())"] == some (.finished ["4", "7"])

#guard main ["try:", "    try: print(1)", "    except: print(2)", "    else: raise \"escaped\"",
  "except e: print(e)"] == some (.finished ["1", "escaped"])

#guard main ["try: raise Error(\"item \", 3, True)", "except e: print(e)"] ==
  some (.finished ["item 3True"])

#guard outcome ["@fieldwise_init", "struct Error:", "    var n: Int", "def main():",
  "    try: raise 1", "    except e: print(e)"] == some (.finished ["1"])
#guard outcome ["@fieldwise_init", "struct Error:", "    var n: Int", "def main():",
  "    print(Error(1))"] == some (.rejected ⟨"main", .notPrintable (.struct "Error")⟩)

end MojoGrimoireTest.Parse.Errors
