import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Tests of values that hold a pointer (#1822). Each expected outcome is the
compiler's (the pinned nightly), as `tests/sweep/held-pointers/` records it.
-/

namespace MojoGrimoireTest.Elab.GivenLast

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

private def go (decls body : List String) : Option Outcome :=
  (parseSubset ("\n".intercalate (decls ++ "def main() raises:" :: body.map ("    " ++ ·)))).toOption.map (run · 100000)

/-- A value `v` that holds a pointer to `r`. The type `T` has the copy initializer `copy`. -/
private def held (body : List String) (copy : List String := ["    def __init__(out self, *, copy: Self):", "        self.n = copy.n + 100"]) :
    Option Outcome :=
  go (["@fieldwise_init", "struct T(ImplicitlyCopyable):", "    var n: Int"] ++ copy ++
     ["    def __deinit__(deinit self):", "        print(\"del\", self.n)",
      "struct V[mut: Bool, //, o: Origin[mut=mut]](ImplicitlyCopyable):", "    var p: Pointer[T, Self.o]", "    var t: T",
      "    def __init__(out self, p: Pointer[T, Self.o]):", "        self.p = p", "        self.t = T(5)",
      "    def into(var self) -> Int:", "        return self.t.n"])
    (["var r = T(1)", "var v = V(Pointer(to=r))", "print(\"A\")"] ++ body)

-- The value moves into the call that takes it last, and what it points to dies after the call.
#guard held ["var s = v.into()", "print(s)"] == some (.finished ["A", "del 5", "del 1", "5"])
-- One that is copied bit by bit is copied there too.
#guard held ["var s = v.into()", "print(s)"] [] == some (.finished ["A", "del 5", "del 5", "del 1", "5"])
-- A value that nothing uses dies before what it points to.
#guard held [] == some (.finished ["del 5", "del 1", "A"])

-- A pointer to a value that holds a pointer. A change of the inner list ends neither.
#guard go [] ["var xs: List[Int] = [1, 2]", "var v = (Pointer(to=xs), 1)", "var p = Optional(Pointer(to=v))",
    "xs.append(3)", "print(p.value()[][1])"] == some (.finished ["1"])

end MojoGrimoireTest.Elab.GivenLast
