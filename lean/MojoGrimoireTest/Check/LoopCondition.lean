import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run

/-!
Tests of a `while` loop whose condition moves a value out (#272). The
condition runs again at the start of each iteration, so the body must
assign the value again before it ends, or the next test reads a moved
value: the compiler rejects that as a use of an uninitialized value. A
body that does assign it again runs, and the value is destroyed in the
test when `and` or `or` skips the operand that moves it, as when `i < 2`
ends `i < 2 and r^.take()`. The same destruction occurs in a Boolean
expression or an `if` condition (#93). Each expected outcome is the
compiler's. The programs are parsed from text, one line per string,
after the shared declarations.
-/

namespace MojoGrimoireTest.Check.LoopCondition

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- The declarations every program starts with. -/
private def decls : List String := [
  "@fieldwise_init",
  "struct Res(Movable):",
  "    var id: Int",
  "    var go: Bool",
  "    def take(var self) -> Bool:",
  "        print(\"take\", self.id)",
  "        return self.go",
  "    def __deinit__(deinit self):",
  "        print(\"drop\", self.id)",
  "def check(var r: Res) -> Bool:",
  "    print(\"check\", r.id)",
  "    return r.go",
  "def pick(flag: Bool) -> Bool:",
  "    print(\"left\", flag)",
  "    return flag"]

/-- Parses a `main` whose body is the lines `ls`, after the declarations. -/
private def prog (ls : List String) : Option Program :=
  (parse ("\n".intercalate (decls ++ "def main():" :: ls))).toOption

/-- The class of error a `main` whose body is the lines `ls` is rejected
with, or `none` if it is accepted. -/
private def verdict (ls : List String) : Option (Option CheckError) :=
  (prog ls).map fun p => match checkProgram p with
    | .ok () => none
    | .error r => some r.error

/-- Parses, checks and runs a `main` whose body is the lines `ls`. -/
private def inMain (ls : List String) : Option Outcome := (prog ls).map (run · 100000)

private def a : Place := .var "a"

-- A skipped call consumes neither its receiver nor its argument. Each
-- value dies after the left operand runs, before the result is printed.
#guard inMain ["    var a = Res(1, False)", "    var b = pick(True) or a^.take()", "    print(b)",
    "    var c = Res(2, True)", "    var d = pick(False) and check(c^)", "    print(d)"] ==
  some (.finished ["left True", "drop 1", "True", "left False", "drop 2", "False"])

-- The same drop precedes the branch taken by an `if` (#93).
#guard inMain ["    var e = Res(3, True)", "    if pick(False) and e^.take():",
    "        print(\"then\")", "    else:", "        print(\"else\")",
    "    var f = Res(4, False)", "    if pick(True) or check(f^):", "        print(\"then\")",
    "    print(\"after\")"] ==
  some (.finished ["left False", "drop 3", "else", "left True", "drop 4", "then", "after"])

-- `while check(a^): i += 1`: the second test reads `a`, moved by the first.
#guard verdict ["    var a = Res(1, True)", "    var i = 0", "    while check(a^):",
    "        i += 1", "    print(i)"] == some (some (.uninitializedUse a))

-- The same when the first test is False, so the body never runs.
#guard verdict ["    var a = Res(1, False)", "    var i = 0", "    while check(a^):",
    "        i += 1", "    print(i)"] == some (some (.uninitializedUse a))

-- Only in one operand of `and` or `or`, which may not run: still rejected.
#guard verdict ["    var a = Res(1, True)", "    var i = 0", "    while i < 2 and a^.take():",
    "        i += 1", "    print(i)"] == some (some (.uninitializedUse a))
#guard verdict ["    var a = Res(1, True)", "    var i = 0", "    while i < 2 or check(a^):",
    "        i += 1", "    print(i)"] == some (some (.uninitializedUse a))

-- The body assigns `a` again in one branch only.
#guard verdict ["    var a = Res(1, True)", "    var i = 0", "    while check(a^):",
    "        if i == 0:", "            a = Res(2, True)", "        i += 1", "    print(i)"] ==
  some (some (.uninitializedUse a))

-- The body assigns `a` again: each test moves a new value.
#guard inMain ["    var a = Res(1, True)", "    var i = 0", "    while check(a^):",
    "        a = Res(2 + i, i < 1)", "        i += 1", "    print(i)"] ==
  some (.finished ["check 1", "drop 1", "check 2", "drop 2", "check 3", "drop 3", "2"])

-- In both branches.
#guard inMain ["    var a = Res(1, True)", "    var i = 0", "    while check(a^):",
    "        if i == 0:", "            a = Res(2, True)", "        else:",
    "            a = Res(3, False)", "        i += 1", "    print(i)"] ==
  some (.finished ["check 1", "drop 1", "check 2", "drop 2", "check 3", "drop 3", "2"])

-- `i < 2` ends the loop without running `a^.take()`: `a` holds a value,
-- destroyed in the test, where `and` skips the call.
#guard inMain ["    var a = Res(1, True)", "    var i = 0", "    while i < 2 and a^.take():",
    "        a = Res(2 + i, True)", "        i += 1", "    print(i)"] ==
  some (.finished ["take 1", "drop 1", "take 2", "drop 2", "drop 3", "2"])

-- `i < 2` skips `check(a^)`: `a`, which the body assigns again before any
-- use, dies in the test, before the body runs.
#guard inMain ["    var a = Res(1, False)", "    var i = 0", "    while i < 2 or check(a^):",
    "        print(\"body\", i)", "        a = Res(10 + i, False)", "        i += 1",
    "    print(\"after\", i)"] ==
  some (.finished ["drop 1", "body 0", "drop 10", "body 1", "check 11", "drop 11", "after 2"])

-- A test that only reads `b.go`, in an `if` branch, with a body that
-- assigns `b` again before any use: `b` dies at the start of the body or
-- right after the loop, before the branch ends.
#guard inMain ["    var i = 0", "    if i < 1:", "        var b = Res(10, False)",
    "        while b.go:", "            b = Res(20, False)", "        print(\"then\")",
    "    print(\"after\")"] ==
  some (.finished ["drop 10", "then", "after"])

-- `a^.take()` ends the loop: `a` was consumed, and is not destroyed again.
#guard inMain ["    var a = Res(1, True)", "    var i = 0", "    while a^.take():",
    "        a = Res(2 + i, i < 1)", "        i += 1", "    print(i)"] ==
  some (.finished ["take 1", "drop 1", "take 2", "drop 2", "take 3", "drop 3", "2"])

-- The last test moved `a` out, so reading it after the loop is rejected.
#guard inMain ["    var a = Res(1, True)", "    var i = 0", "    while check(a^):",
    "        a = Res(2, False)", "        i += 1", "    print(i, a.id)"] ==
  some (.rejected ⟨"main", .uninitializedUse (.field a "id")⟩)

end MojoGrimoireTest.Check.LoopCondition
