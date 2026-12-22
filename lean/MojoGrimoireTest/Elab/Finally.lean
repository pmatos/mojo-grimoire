import MojoGrimoire.Check.Instantiate
import MojoGrimoire.Interp.Run
import MojoGrimoire.Parse.Subset

/-!
Tests of the ways through a `finally` (#1460): its cleanup runs on every way
out of the body, with the state and the destructions of that way. Each
program was run on the pinned compiler; more of them, with their recorded
results, are under `tests/conformance/errors/` and `tests/sweep/finally/`.
-/

namespace MojoGrimoireTest.Elab.Finally

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Elab MojoGrimoire.Parse
open MojoGrimoire.Interp

/-- A type whose values say when they die, and helpers that read one, take
one and raise. -/
private def header (conforms : String) : List String := [
  "@fieldwise_init", s!"struct W({conforms}):", "    var n: Int",
  "    def __deinit__(deinit self):", "        print(\"del\", self.n)",
  "def use(w: W):", "    print(\"use\", w.n)",
  "def eat(var w: W):", "    print(\"eat\", w.n)",
  "def bad() raises:", "    raise Error(\"bad\")"]

private def source (f main : List String) (conforms : String) : String :=
  "\n".intercalate (header conforms ++ f ++ ["def main():"] ++ main.map ("    " ++ ·)) ++ "\n"

/-- The lines that the program prints when it finishes. -/
private def output (f main : List String) (conforms := "Movable") : Option (List String) :=
  match (parseSubset (source f main conforms)).toOption.map (run · 100000 maxDepth) with
  | some (.finished ls) => some ls
  | _ => none

/-- The error of the program, or `none` when it is accepted. -/
private def rejection (f : List String) (conforms := "Movable") : Option CheckError :=
  match parse (source f ["print(1)"] conforms) with
  | .error _ => none
  | .ok p => match checkProgram p with
    | .ok () => none
    | .error r => some r.error

-- The cleanup reads the variable that the `return` names, in and out of a loop.
#guard output ["def f(n: Int) -> Int:", "    var i = n", "    try:", "        return i",
  "    finally:", "        i += 1", "        print(i)"] ["print(f(2))"] == some ["3", "2"]
#guard output ["def f(n: Int) -> Int:", "    for i in range(1, n):", "        try:", "            return i",
  "        finally:", "            print(i)", "    return -1"] ["print(f(2))"] == some ["1", "1"]

/-- A function that returns its variable as `value`, with the cleanup `clause`. -/
private def returning (value : String) (clause : List String) : List String :=
  ["def f() -> W:", "    var a = W(1)", "    try:", s!"        return {value}", "    finally:"] ++
    clause.map ("        " ++ ·)

-- `return a` moves when the cleanup does not read `a` before assigning it,
-- and copies otherwise.
#guard output (returning "a" ["print(\"fin\")"]) ["use(f())"] "ImplicitlyCopyable, RegisterPassable" == some ["fin", "use 1", "del 1"]
#guard output (returning "a" ["a = W(9)", "use(a)"]) ["use(f())"] "ImplicitlyCopyable, RegisterPassable" ==
  some ["use 9", "del 9", "use 1", "del 1"]
#guard output (returning "a" ["use(a)"]) ["use(f())"] "ImplicitlyCopyable" ==
  some ["use 1", "del 1", "use 1", "del 1"]
-- Another type must be moved with `^`, and is then gone for the cleanup.
#guard rejection (returning "a" ["use(a)"]) == some (.implicitCopy (.struct "W"))
#guard rejection (returning "a^" ["use(a)"]) matches some (.uninitializedUse _)
#guard rejection (returning "a^" ["a = W(2)", "use(a)"]) == none

-- A value that only the normal end uses dies before the cleanup of a `return`.
#guard output ["def f(k: Int) -> Int:", "    var a = W(1)", "    try:", "        if k == 1:",
    "            return 5", "    finally:", "        print(\"fin\")", "    use(a)", "    return 6"]
  ["print(f(1))", "print(f(0))"] == some ["del 1", "fin", "5", "fin", "use 1", "del 1", "6"]

-- A variable moved on one way is missing in the cleanup on that way only.
private def movedOn (way : String) : List String :=
  ["def f(k: Int) -> Int:", "    var a = W(1)", "    for i in range(2):", "        try:", "            if k == i:",
    "                eat(a^)", s!"                {way}", "        finally:", "            print(\"fin\")",
    "        use(a)", "    return 6"]
#guard rejection (movedOn "return 5") == none
#guard rejection (movedOn "break") == none
#guard rejection (movedOn "continue") matches some (.uninitializedUse _)
#guard output (movedOn "return 5") ["print(f(1))"] == some ["fin", "use 1", "eat 1", "del 1", "fin", "5"]

-- A cleanup that leaves by itself destroys the value of the `return`: before
-- it starts, or where its branch does.
#guard output ["def f() -> W:", "    try:", "        return W(1)", "    finally:", "        print(\"fin\")",
  "        return W(5)"] ["use(f())"] == some ["del 1", "fin", "use 5", "del 5"]
#guard output ["def f(k: Int) -> W:", "    try:", "        return W(1)", "    finally:", "        print(\"fin\")",
  "        if k == 1:", "            return W(5)"] ["use(f(0))", "use(f(1))"] ==
  some ["fin", "use 1", "del 1", "fin", "del 1", "use 5", "del 5"]
#guard output ["def f() raises -> W:", "    try:", "        return W(1)", "    finally:", "        bad()"]
  ["try:", "    use(f())", "except:", "    print(\"caught\")"] == some ["del 1", "caught"]

-- A cleanup fills a `mut` parameter that the `return` left empty.
#guard output ["def f(mut w: W) -> Int:", "    try:", "        eat(w^)", "        return 5", "    finally:",
  "        w = W(3)"] ["var w = W(1)", "print(f(w))", "use(w)"] ==
  some ["eat 1", "del 1", "5", "use 3", "del 3"]

-- The explicit form holds a copy of the cleanup for each way that the body
-- can take, and erases to the program as written.
private def body (f : List String) : Option (List Stmt × List Stmt) := do
  let p ← (parse (source f ["print(1)"] "Movable")).toOption
  let d ← p.funs.find? (·.name == "f")
  let e ← (elabProgram p).funs.find? (·.name == "f")
  pure (d.body, e.body)

/-- The ways for which the cleanup `clause` holds copies. -/
private def copied : List Stmt → List Way
  | [.ifElse c _ rest] => (wayOf c).toList ++ copied rest
  | _ => []

/-- The ways for which the first `finally` of a block, or of the loops in it, holds copies. -/
private def copies : List Stmt → List Way
  | [] => []
  | .ifElse c _ clause :: rest => if c == .call "$finally" [] then copied clause else copies rest
  | .whileLoop _ b :: rest => copies b ++ copies rest
  | _ :: rest => copies rest

#guard (body (returning "a^" ["print(\"fin\")"])).map (copies ·.2) == some [.returned]
#guard (body (movedOn "break")).map (copies ·.2) == some [.exit .breakLoop]
#guard (body (movedOn "bad()")).map (copies ·.2) == some [.raised]
#guard (body (returning "a^" ["print(\"fin\")"])).map (fun b => stripBlock b.2 == b.1) == some true
#guard (body (movedOn "break")).map (fun b => stripBlock b.2 == b.1) == some true

end MojoGrimoireTest.Elab.Finally
