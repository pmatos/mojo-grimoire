import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Tests of t-strings (#1820): what they write, and what one that a variable
holds refers to. Each verdict is the pinned compiler's for the program.
-/

namespace MojoGrimoireTest.Parse.Templates

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

private def noisy := ["struct P(Writable):", "    var n: Int",
  "    def __init__(out self, n: Int):", "        self.n = n",
  "    def __deinit__(deinit self):", "        print(\"del\", self.n)",
  "    def write_to(self, mut writer: Some[Writer]):", "        print(\"w\")",
  "        writer.write(t\"P({self.n})\")", "def e(n: Int) -> Int:", "    print(\"e\", n)", "    return n",
  "def fail(n: Int) raises:", "    raise t\"no {n}\""]

/-- Parses and runs the program, as the driver does; a syntax error, or a
construct outside the subset, gives `none`. -/
private def outcome (body : List String) : Option Outcome :=
  match parseSubset ("\n".intercalate (noisy ++
    ["def main():", "    var x = 3", "    var s: String = \"ab\""] ++ body.map ("    " ++ ·)) ++ "\n") with
  | .ok prog => some (run prog 100000)
  | .error _ => none

private def prints (body out : List String) : Bool :=
  outcome body == some (.finished out)

/-- Whether the program is rejected in `main` with an error that `e` accepts. -/
private def rejects (body : List String) (e : CheckError → Bool) : Bool :=
  match outcome body with
  | some (.rejected r) => r.decl == "main" && e r.error
  | _ => false

-- The text and the holes.
#guard prints ["print(t\"a{x}b{x + 1}\")"] ["a3b4"]
#guard prints ["print(t\"{{{x}}} {\"q\"} {t\"<{s}>\"}\")"] ["{3} q <ab>"]
#guard prints ["print(rt\"\\n{x}\" t\"\\\\{x}\" t'{s}')"] ["\\n3\\3ab"]
#guard prints ["print(t\"\"\"a", "{x", "  + 1}", "b\"\"\")"] ["a", "    4", "    b"]
#guard prints ["print(t\"{x}\", x, sep=\"-\", end=\"!\")", "print()"] ["3-3!"]
#guard (outcome ["print(t\"a}\")"]).isNone
#guard (outcome ["print(t\"{}\")"]).isNone

-- A t-string that a variable holds shows a later change of what it names, but
-- not of what was computed when it was made.
#guard prints ["var t = t\"{x} {x + 1} {s}\"", "x = 5", "s += \"c\"", "print(t)"] ["5 4 abc"]
#guard prints ["var t = t\"{x}\"", "var u = t\"<{t}>\"", "x = 5", "print(u, t)"] ["<5> 5"]
#guard prints ["var t = t\"{e(1)}{e(2)}\"", "print(\"-\")", "print(t, t)"] ["e 1", "e 2", "-", "12 12"]
#guard prints ["_ = t\"{e(1)}\"", "print(\"-\")"] ["e 1", "-"]

-- It keeps alive what it refers to and what it holds.
#guard prints ["var t = t\"{P(1)}\"", "print(\"-\")", "print(t)", "print(\"-\")"] ["-", "w", "P(1)", "del 1", "-"]
#guard prints ["var p = P(1)", "var t = t\"{p}\"", "print(\"-\")"] ["del 1", "-"]
#guard rejects ["var p = P(1)", "var t = t\"{p}\"", "var q = p^", "print(t)", "print(q.n)"]
  (· matches .uninitializedUse ..)

-- `String` writes a t-string once, and an error or two values twice.
#guard prints ["print(String(t\"{P(1)}\"))"] ["w", "del 1", "P(1)"]
#guard prints ["print(String(t\"{P(1)}\", 2))"] ["w", "w", "del 1", "P(1)2"]
#guard prints ["var w = String()", "w.write(t\"{x}-\", 4)", "print(w, \"{}!\".format(t\"{x}\"))"] ["3-4 3!"]
#guard prints ["try:", "    fail(x)", "except err:", "    print(err)"] ["no 3"]
#guard (outcome ["try:", "    raise t\"no {x}\"", "except err:", "    print(err)"]).isNone

-- It is no text, and no two have one type.
#guard rejects ["var u: String = t\"{x}\"", "print(u)"] (· matches .typeMismatch ..)
#guard rejects ["var t = t\"{x}\"", "t = t\"{x}\"", "print(t)"] (· matches .typeMismatch ..)
#guard rejects ["var t = t\"{x}\"", "var u = t", "print(u)"] (· matches .implicitCopy ..)

-- A list or a tuple that holds one with a hole is outside the subset.
#guard (outcome ["var l = (t\"{x}\", 1)", "x = 4", "print(l)"]).isNone
#guard prints ["print((t\"a\", 1))"] ["(a, 1)"]

end MojoGrimoireTest.Parse.Templates
