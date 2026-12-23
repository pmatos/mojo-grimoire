import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-! The special methods of a program's structs that answer a call, a subscript,
an attribute or a conversion (#2047). Each outcome is the pinned compiler's. -/

namespace MojoGrimoireTest.Parse.OwnMethods

open MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

private def outcome (source : List String) : Option Outcome :=
  (parseSubset ("\n".intercalate source)).toOption.map (run · 100000)

private def finishes (source lines : List String) : Bool :=
  outcome source == some (.finished lines)

private def rejects (source : List String) (p : CheckError → Bool) : Bool :=
  (outcome source).any fun
    | .rejected r => p r.error
    | _ => false

/-- The struct `A` with one `Int` and the lines `ms` of its methods. -/
private def a (ms : List String) (traits : String := "Copyable") : List String :=
  ["@fieldwise_init", "struct A(" ++ traits ++ "):", "    var n: Int"] ++ ms.map ("    " ++ ·)

-- Of several `__call__`, the one that fits runs, on a temporary too.
#guard finishes (a ["def __call__(self, i: Int) -> String: return String(\"call \", self.n + i)",
   "def __call__(self, s: String) -> String: return \"str \" + s",
   "def __call__(self, i: Int, j: Int) -> String: return String(\"two \", i + j)"] ++
  ["def main():", "    var a = A(1)", "    print(a(4))", "    print(A(1)(\"a\"))",
   "    print(a(1, 2))"])
  ["call 5", "str a", "two 3"]
-- Brackets after a value with no getter give the parameters, and an argument
-- left out its default.
#guard finishes (a ["def __call__[k: Int](self, i: Int = 7) -> Int: return k * 10 + i"] ++
  ["@fieldwise_init", "struct B(Copyable):", "    var n: Int",
   "    def __call__(self, i: Int = 7) -> Int: return i", "def main():", "    var a = A(1)",
   "    print(B(2)(), a[3](4))"])
  ["7 34"]
-- Several getters.
#guard finishes (a ["def __getitem__(self, i: Int) -> String: return String(\"int \", i)",
   "def __getitem__(self, s: String) -> String: return \"str \" + s"] ++
  ["def main():", "    var a = A(1)", "    print(a[1])", "    print(a[\"b\"])"])
  ["int 1", "str b"]
-- A member comes before what `__getattr__` answers. With a setter the
-- attribute is a place.
#guard finishes (a ["def own(self, i: Int) -> String: return String(\"own \", i)",
   "def __getattr__(self, name: String) -> Int:", "    print(\"get\", name)",
   "    return self.n", "def __setattr__(mut self, name: String, v: Int):",
   "    print(\"set\", name, v)", "    self.n = v"] ++
  ["def main():", "    var a = A(1)", "    print(a.x)", "    a.x += 5", "    print(a.n)",
   "    print(a.own(3))"])
  ["get x", "1", "get x", "set x 6", "6", "own 3"]
-- An attribute of an attribute.
#guard finishes (a ["def __getattr__(self, name: String) -> A:", "    print(\"get\", name)",
   "    return A(self.n + 1)"] ++
  ["def main():", "    print(A(1).x.y.n)"])
  ["get x", "get y", "3"]
-- What an attribute gives is called.
#guard finishes (a ["def __getattr__(self, name: StringSpan) -> B: return B(self.n)"] ++
  ["@fieldwise_init", "struct B(Copyable):", "    var n: Int",
   "    def __call__(self, i: Int) -> Int: return self.n + i", "def main():",
   "    print(A(1).anything(8))"])
  ["9"]
#guard rejects (a ["def __getattr__(self, name: String) -> Int: return 1"] ++
  ["def main():", "    var a = A(1)", "    a.x = 3"]) (· matches .immutablePlace ..)
-- Conversions whose methods may raise.
#guard finishes (a ["def __float__(self) raises -> Float64: return 2.5",
   "def __int__(self) raises -> Int: return self.n"] "FloatableRaising, IntableRaising" ++
  ["def main() raises:", "    print(Float64(A(3)))", "    print(Int(A(3)))"])
  ["2.5", "3"]
#guard rejects (a ["def __len__(self) raises -> Int: return 2"] "SizedRaising" ++
  ["def main():", "    print(len(A(3)))"]) (· matches .raisingCall ..)
-- `Bool(a)` needs the trait `Boolable`, and a condition only the method, but
-- one that gives a `Bool`.
#guard rejects (a ["def __bool__(self) -> Bool: return True"] ++
  ["def main():", "    print(Bool(A(3)))"]) (· matches .noMatchingInit ..)
#guard rejects (a ["def __bool__(self) -> Int: return 1"] ++
  ["def main():", "    if A(3): print(\"yes\")"]) (· matches .missingMethod _ "__bool__")

end MojoGrimoireTest.Parse.OwnMethods
