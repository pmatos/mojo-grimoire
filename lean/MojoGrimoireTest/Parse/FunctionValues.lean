import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Tests of a function of the program used as a value (#418). The value is
called, copied, passed, returned and held in a list; its misuse is rejected
with the compiler's class, and `f^`, a subscript, a field and a method of a
function's name stay outside the subset (exit 3), at the line where their
statement starts. A variable or a parameter of its name hides it, for the rest
of its block. The target of an assignment, `f = 5` or `f += 1`, is
`immutablePlace` (#431). Each verdict is the pinned compiler's.
-/

namespace MojoGrimoireTest.Parse.FunctionValues

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- How the driver reads the program whose lines are `ls`. -/
private def readLines (ls : List String) : Except ReadError Program :=
  parseSubset ("\n".intercalate ls)

/-- Whether the program whose lines are `ls` is outside the subset as the
construct `m`, at the line `n`. -/
private def outside (ls : List String) (n : Nat) (m : String) : Bool :=
  match readLines ls with
  | .error e => e == .outside ⟨n, m⟩
  | .ok _ => false

/-- The outcome of a run of the program whose lines are `ls`, once read as
the driver reads it; `none` when it is not read. -/
private def runLines (ls : List String) : Option Outcome :=
  match readLines ls with
  | .ok prog => some (run prog 100000)
  | .error _ => none

/-- The function `f`, on lines 1 and 2, and the struct `P`, on lines 3 to
6, then `main`, on line 7, whose body is `body`, from line 8. -/
private def inMain (body : List String) : List String :=
  ["def f() -> Int:", "    return 1",
   "struct P:", "    var v: Int", "    def __init__(out self, v: Int):", "        self.v = v",
   "def main():"] ++ body.map ("    " ++ ·)

private def fValue : String := outsideFunValue "f"

/-- Whether the program whose lines are `ls` is rejected in `main` with
an error that `p` accepts. -/
private def rejectedAs (ls : List String) (p : CheckError → Bool) : Bool :=
  match runLines ls with
  | some (.rejected ⟨"main", e⟩) => p e
  | _ => false

-- The function as a value: bound, copied, called, held in a list,
-- discarded, and `main` itself.
#guard runLines (inMain ["var x = f", "print(x())"]) == some (.finished ["1"])
#guard runLines (inMain ["var g = f", "var h = g", "print(h(), g())"]) == some (.finished ["1 1"])
#guard runLines (inMain ["var xs = [f, f]", "print(xs[1]())"]) == some (.finished ["1"])
#guard runLines (inMain ["_ = f", "print(2)"]) == some (.finished ["2"])
#guard runLines (inMain ["f", "print(2)"]) == some (.finished ["2"])
#guard runLines (inMain ["var x = main", "print(1)"]) == some (.finished ["1"])
-- Passed to a function, returned from one, and from a method.
#guard runLines ["def f() -> Int:", "    return 1", "def g(k: def() thin -> Int) -> Int:",
  "    return k() + 1", "def main():", "    print(g(f))"] == some (.finished ["2"])
#guard runLines ["def f() -> Int:", "    return 1", "def g() -> def() thin -> Int:", "    return f",
  "def main():", "    print(g()())"] == some (.finished ["1"])
#guard runLines ["def f() -> Int:", "    return 1", "struct P:", "    var v: Int",
  "    def __init__(out self):", "        self.v = 0", "    def m(self) -> def() thin -> Int:",
  "        return f", "def main():", "    var p = P()", "    print(p.m()())"] ==
  some (.finished ["1"])

-- Misuse: a function value has no operator, no `__bool__`, no
-- conversion to `Int`, no `Writable` conformance and no memory origin.
#guard rejectedAs (inMain ["var x: Int = f"]) (· matches .typeMismatch ..)
#guard rejectedAs (inMain ["var y = 1", "y = f"]) (· matches .typeMismatch ..)
#guard rejectedAs (inMain ["var g = f", "g = main", "print(1)"]) (· matches .typeMismatch ..)
#guard rejectedAs (inMain ["print(f)"]) (· matches .notPrintable ..)
#guard rejectedAs (inMain ["_ = print(f)"]) (· matches .notPrintable ..)
#guard rejectedAs (inMain ["print(f == f)"]) (· matches .missingMethod ..)
#guard rejectedAs (inMain ["print(f + 1)"]) (· matches .missingMethod ..)
#guard rejectedAs (inMain ["print(not f)"]) (· matches .missingMethod ..)
#guard rejectedAs (inMain ["print(f and True)"]) (· matches .missingMethod ..)
#guard rejectedAs (inMain ["if f:", "    print(1)"]) (· matches .missingMethod ..)
#guard rejectedAs (inMain ["while f:", "    print(1)"]) (· matches .missingMethod ..)
#guard rejectedAs (inMain ["var xs: List[Int] = [1]", "print(xs[f])"]) (· matches .noMatchingMethod ..)
#guard rejectedAs (inMain ["print(len(f))"]) (· matches .noMatchingInit ..)
#guard rejectedAs (inMain ["var p = P(f)"]) (· matches .noMatchingInit ..)
#guard rejectedAs (inMain ["var xs = List[Int](f)"]) (· matches .noMatchingInit ..)
#guard rejectedAs (inMain ["ref r = f"]) (· matches .escapingReference ..)
-- A variable of a function type has no attribute, not even `copy`, and no
-- subscript.
#guard rejectedAs (inMain ["var g = f", "print(g.x)"]) (· matches .unknownAttribute ..)
#guard rejectedAs (inMain ["var g = f", "print(g.copy()())"]) (· matches .unknownAttribute ..)
#guard rejectedAs (inMain ["var g = f", "print(g[0])"]) (· matches .notAList ..)

-- Outside the subset: a transfer, a subscript, a field and a method of a
-- function's name.
#guard outside (inMain ["var x = f^"]) 8 fValue
#guard outside (inMain ["f[0] = 1"]) 8 fValue
#guard outside (inMain ["f[0][1] = 1"]) 8 fValue
#guard outside (inMain ["print(f[0])"]) 8 fValue
#guard outside (inMain ["print(f.x)"]) 8 fValue
#guard outside (inMain ["f.x = 1"]) 8 fValue
#guard outside (inMain ["print(f.copy())"]) 8 fValue
-- Before a variable of its name, and after the block of one, the name is
-- the function, which `print` cannot write.
#guard rejectedAs (inMain ["print(f)", "var f = 3"]) (· matches .notPrintable ..)
#guard rejectedAs (inMain ["if True:", "    var f = 3", "    print(f)", "print(f)"])
  (· matches .notPrintable ..)
-- Whatever other error the program has after it.
#guard outside (inMain ["print(y)", "print(f^)"]) 9 fValue

-- A call of the function, and a variable, a parameter or a field of its
-- name, are unaffected.
#guard runLines (inMain ["print(f())"]) == some (.finished ["1"])
#guard runLines (inMain ["var f = 3", "print(f)"]) == some (.finished ["3"])
#guard runLines (inMain ["var y = 3", "ref f = y", "print(f)"]) == some (.finished ["3"])
#guard runLines (inMain ["if True:", "    var f = 3", "    print(f)", "print(f())"]) ==
  some (.finished ["3", "1"])
#guard runLines ["def f() -> Int:", "    return 1", "def g(f: Int) -> Int:", "    return f",
  "def main():", "    print(g(4))"] == some (.finished ["4"])
#guard runLines ["def f() -> Int:", "    return 1", "struct P:", "    var f: Int",
  "    def __init__(out self, f: Int):", "        self.f = f",
  "    def get(self) -> Int:", "        return self.f",
  "def main():", "    var p = P(2)", "    print(p.f, p.get(), f())"] ==
  some (.finished ["2 2 1"])
-- Names that are no function of the program keep the checker's error: an
-- overloaded function of the standard library, a struct and a method.
#guard runLines (inMain ["var x = len"]) == some (.rejected ⟨"main", .ambiguousCall "len"⟩)
#guard runLines (inMain ["var x = P"]) == some (.rejected ⟨"main", .unknownVariable "P"⟩)

-- Parameter names are local to each function type. A function copied
-- from a place to a literal element converts by parameter names (#1398).
#guard rejectedAs ["def plus(x: Int, y: Int) -> Int:", "    return x + y", "def main():",
  "    var g: def(x: Int, x: Int) thin -> Int = plus", "    print(g(1, 2))"] (· matches .duplicate "x")
#guard runLines ["def inc(x: Int) -> Int:", "    return x + 1", "def main():",
  "    var h = inc", "    var fs: List[def(Int) thin -> Int] = [h]", "    print(fs[0](1))"] ==
  some (.finished ["2"])
#guard runLines ["def seven() -> Int:", "    return 7", "@fieldwise_init", "struct Ops(Movable):",
  "    var copy: def() thin -> Int", "def main():", "    var ops = Ops(seven)", "    print(ops.copy())"] ==
  some (.finished ["7"])

-- A stored value competes like a name, then fails conversion to the
-- nonraising parameter on its nested names (#1414).
#guard rejectedAs ["def apply(f: def(x: Int) thin -> Int) -> Int:", "    return f(1)",
  "def run(g: def(def(Int) thin -> Int) thin -> Int) -> Int:", "    return 1",
  "def run(g: def(def(Int) thin -> Int) thin raises -> Int) -> Int:", "    return 2",
  "def main():", "    var h = apply", "    print(run(h))"]
  (· matches .typeMismatch (.fn _ _ false) _)

-- A leading convention takes precedence over a name, even before a colon.
#guard rejectedAs ["def f(x: Int) -> Int:", "    return x", "def main():",
  "    var g: def(mut: Int) thin -> Int = f", "    print(g(1))"] (· matches .immutablePlace ..)
#guard runLines ["def f(x: Int) -> Int:", "    return x", "def main():",
  "    var g: def(imm mut: Int) thin -> Int = f", "    print(g(1))"] == some (.finished ["1"])
#guard ["out", "deinit", "read", "None", "__is_run_in_comptime_interpreter", "_"].all fun x =>
  !(readLines (inMain [s!"var g: def({x}: Int) thin -> Int"])).isOk

-- Assigning an indirect result may not invalidate its argument, or
-- let an argument invalidate the destination where the result is built.
private def inPlace (body : List String) : List String :=
  ["@fieldwise_init", "struct Cell(Movable):", "    var n: Int",
   "def grow(mut cs: List[Cell]) -> Cell:", "    cs.append(Cell(0))", "    return Cell(len(cs))",
   "def build(x: Cell) -> List[Cell]:", "    return [Cell(x.n + 3)]",
   "def main():", "    var cs: List[Cell] = [Cell(1)]"] ++ body.map ("    " ++ ·)

#guard rejectedAs (inPlace ["var h = grow", "cs[0] = h(cs)"]) (· matches .argumentExclusivity ..)
#guard rejectedAs (inPlace ["var hs = [grow]", "cs[0] = hs[0](cs)"]) (· matches .argumentExclusivity ..)
#guard rejectedAs (inPlace ["var h = build", "cs = h(cs[0])"]) (· matches .argumentExclusivity ..)
#guard runLines (inPlace ["var h = grow", "var ds: List[Cell] = [Cell(2)]",
  "cs[0] = h(ds)", "print(cs[0].n, len(ds))"]) == some (.finished ["2 2"])
#guard runLines (inPlace ["var h = build", "var ds: List[Cell] = [Cell(2)]",
  "cs = h(ds[0])", "print(cs[0].n, ds[0].n)"]) == some (.finished ["5 2"])

end MojoGrimoireTest.Parse.FunctionValues
