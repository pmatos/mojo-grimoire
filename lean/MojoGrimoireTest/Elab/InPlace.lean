import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run

/-!
Tests of where an assignment to an element dies when the value it stores is
built in place (#309). An operation that builds a dropped value, such as a
call, a method call, an initializer or a copy, ends the old element once its
operands are read, before it runs, at the place the indices name once they
are evaluated. That is so unless it reads by reference a place that is not
apart from the element, such as another element of the same list or the
whole list: then the old element dies when the new value is stored, as
[#685](https://github.com/pmatos/mojo-grimoire/issues/685) records for a
call that reads the list. A transfer leaves the old element to the store.
Each expected outcome is the pinned compiler's, but the one that a call
reading the whole list gives (#685). The programs are parsed from text, one
line per string, after the shared declarations.
-/

namespace MojoGrimoireTest.Elab.InPlace

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp
open MojoGrimoire.Elab

/-- The declarations every program starts with. -/
private def decls : List String := [
  "struct T(Movable):",
  "    var n: Int",
  "    def __init__(out self, n: Int):",
  "        print(\"init\", n)",
  "        self.n = n",
  "    def __deinit__(deinit self):",
  "        print(\"del T\", self.n)",
  "def mk(n: Int) -> T:",
  "    print(\"mk\", n)",
  "    return T(n)",
  "def take(x: T) -> T:",
  "    print(\"take\", x.n)",
  "    return T(9)",
  "def takeInt(v: Int) -> T:",
  "    print(\"takeInt\", v)",
  "    return T(9)",
  "def takeList(xs: List[T]) -> T:",
  "    print(\"takeList\", len(xs))",
  "    return T(9)",
  "def idx(i: Int) -> Int:",
  "    print(\"idx\", i)",
  "    return i"]

/-- Parses a `main` whose body is the lines `ls`, after the declarations. -/
private def prog (ls : List String) : Option Program :=
  (parse ("\n".intercalate (decls ++ "def main():" :: ls))).toOption

/-- Parses, checks and runs a `main` whose body is the lines `ls`. -/
private def inMain (ls : List String) : Option Outcome := (prog ls).map (run · 100000)

-- `hs[0] = mk(9)` builds `T(9)` in the element: the old element dies before
-- it. `x = mk(5)` does the same, dropping `x` before the call.
#guard inMain ["    var hs: List[T] = [T(7), T(8)]", "    hs[0] = mk(9)",
  "    var x = T(4)", "    x = mk(5)", "    print(hs[0].n, x.n)"] ==
  some (.finished ["init 7", "init 8", "del T 7", "mk 9", "init 9", "init 4", "del T 4",
    "mk 5", "init 5", "9 5", "del T 5", "del T 9", "del T 8"])

-- The index of the place is evaluated once, before the old element dies.
#guard inMain ["    var hs: List[T] = [T(7), T(8)]", "    hs[idx(1)] = mk(1)",
  "    print(hs[1].n)"] ==
  some (.finished ["init 7", "init 8", "idx 1", "del T 8", "mk 1", "init 1", "1", "del T 7",
    "del T 1"])

-- An operand that is apart from the element, a place of another list, a
-- variable or an `Int` field, leaves the old element to die before the
-- call; one that is an element of the same list keeps it alive to the store.
#guard inMain ["    var ws: List[T] = [T(4), T(5)]", "    var hs: List[T] = [T(7), T(8)]",
  "    var u = T(3)", "    hs[0] = take(ws[0])", "    hs[1] = take(hs[0])",
  "    hs[1] = take(u)", "    hs[1] = takeInt(hs[0].n)", "    print(hs[0].n, hs[1].n)"] ==
  some (.finished ["init 4", "init 5", "init 7", "init 8", "init 3", "del T 7", "take 4",
    "init 9", "del T 4", "del T 5", "take 9", "init 9", "del T 8", "del T 9", "take 3",
    "init 9", "del T 3", "del T 9", "takeInt 9", "init 9", "9 9", "del T 9", "del T 9"])

-- A call that reads the whole list keeps the old element alive to the store
-- (#685): the compiler ends it once the operands are read.
#guard inMain ["    var hs: List[T] = [T(7), T(8)]", "    hs[0] = takeList(hs)",
  "    print(hs[0].n)"] ==
  some (.finished ["init 7", "init 8", "takeList 2", "init 9", "del T 7", "9", "del T 9",
    "del T 8"])

-- A transfer builds nothing in place: the old element dies at the store.
#guard inMain ["    var hs: List[T] = [T(7), T(8)]", "    var u = T(3)", "    hs[1] = u^",
  "    print(hs[1].n)"] ==
  some (.finished ["init 7", "init 8", "init 3", "del T 8", "3", "del T 7", "del T 3"])

-- A nested element and an array's element die before the call too.
#guard inMain ["    var mm: List[List[T]] = [[T(1), T(2)]]", "    mm[0][0] = mk(4)",
  "    print(\"mid\")", "    var arr: Array[T, 2] = [T(5), T(6)]", "    arr[1] = mk(7)",
  "    print(mm[0][0].n, arr[1].n)"] ==
  some (.finished ["init 1", "init 2", "del T 1", "mk 4", "init 4", "mid", "init 5", "init 6",
    "del T 6", "mk 7", "init 7", "4 7", "del T 5", "del T 7", "del T 4", "del T 2"])

end MojoGrimoireTest.Elab.InPlace
