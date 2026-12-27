import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Tests of closures that end what a value holds, and of what the methods of collections need of values that
must be destroyed by a call (#2051). Each expected outcome is the compiler's (the pinned nightly), as
`closures_*`, `named_*` and `sets_*.cases.json` in `tests/sweep/explicit-containers` record it.
-/

namespace MojoGrimoireTest.Parse.ClosureEnds

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

private def decls : List String :=
  ["from std.collections import Deque, Set", "from std.memory import ArcPointer",
   "@fieldwise_init", "struct L(Copyable, Hashable, Equatable, not Deinitable):", "    var n: Int",
   "    def close(deinit self): print(\"close\", self.n)",
   "def seen(var n: Int): print(\"seen\", n)"]

private def outcome (body : List String) (pre : List String := []) : Option Outcome :=
  match parseSubset ("\n".intercalate (decls ++ pre ++ ["def main() raises:"] ++ body.map ("    " ++ ·))) with
  | .ok p => some (run p 100000)
  | .error (.rejected r) => some (.rejected r)
  | .error _ => none

private def prints (out body : List String) (pre : List String := []) : Bool := outcome body pre == some (.finished out)

private def rejects (is : CheckError → Bool) (body : List String) (pre : List String := []) : Bool :=
  match outcome body pre with
  | some (.rejected r) => is r.error
  | _ => false

private def adds : List String := ["var t = 0", "def f(var x: L) {mut t}:", "    t += x.n", "    x^.close()"]

-- A closure that changes a variable takes each value.
#guard prints ["close 1", "close 2", "3"] (adds ++ ["var d = Deque(L(1), L(2))", "d^.deinit_with(f)", "print(t)"])
#guard prints ["0", "close 4", "4"]
  (adds ++ ["var a = ArcPointer(L(4))", "var b = a", "a^.deinit_with(f)", "print(t)", "b^.deinit_with(f)", "print(t)"])
#guard prints ["close 1", "close 2", "3"] (adds ++ ["var d: List[L] = [L(1), L(2)]", "d^.deinit_with(f)", "print(t)"])
#guard prints ["0"] (adds ++ ["var d: Optional[L] = None", "d^.deinit_with(f)", "print(t)"])
-- One that only borrows a value would lose it.
#guard rejects (· matches .missingExplicitDestruction _)
  ["var t = 0", "def f(x: L) {mut t}:", "    t += x.n", "var d = Deque(L(1), L(2))", "d^.deinit_with(f)"]
-- A compile-time parameter is no function by its name, and a tuple's method takes none of one type.
#guard rejects (· matches .typeMismatch ..) ["f[seen]([1])"]
  ["def f[g: def(var Int) thin -> None](var s: List[Int]):", "    s^.deinit_with(g)"]
#guard rejects (· matches .typeMismatch ..) ["var t = (L(1), L(2))", "t^.deinit_with(L.close)"]
#guard rejects (· matches .typeMismatch ..) ["deinit(L(1))"]
-- Sets of such values can be compared, and lose no element.
#guard prints ["1"] ["print(1)"] ["def f(a: Set[L], b: Set[L]) -> Bool:", "    return a == b or a <= b or a.isdisjoint(b)"]
#guard rejects (· matches .violatedConstraint ..) ["print(1)"] ["def f(mut a: Set[L], k: L) raises:", "    a.remove(k)"]
-- `pop` gives the value away and destroys the key.
#guard rejects (· matches .missingExplicitDestruction _) ["print(1)"]
  ["def f[V: Movable](mut d: Dict[Int, V]) raises:", "    var v = d.pop(1)"]
-- A function that nothing calls is checked with its parameters all the same.
#guard rejects (· matches .partiallyDestroyed _) ["print(1)"]
  ["@fieldwise_init", "struct A(Movable):", "    var x: Int", "@fieldwise_init", "struct B(Movable):", "    var a: A",
   "@fieldwise_init", "struct C(Movable):", "    var b: B",
   "def f[n: Int](mut c: C):", "    if c.b.a.x > n:", "        c.b = B(A(1))", "    else:", "        c.b.a = A(2)"]
-- Calls in the arguments of calls take no longer at each level.
#guard prints ["40"] ["var s = S()", "print(" ++ (List.range 40).foldl (fun e _ => s!"s.next({e})") "0" ++ ")"]
  ["@fieldwise_init", "struct S:", "    def next(self, i: Int) -> Int:", "        return i + 1"]

end MojoGrimoireTest.Parse.ClosureEnds
