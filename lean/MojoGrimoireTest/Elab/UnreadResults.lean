import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run

/-!
Results of calls that nothing reads (#1592, rule 7 of
`tests/sweep/destruction/README.md`): the result of a call that a new
variable would hold dies before the call's temporaries, and that of an
assignment, a literal or a call that may raise after them.
-/

namespace MojoGrimoireTest.Elab.UnreadResults

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Elab MojoGrimoire.Interp MojoGrimoire.Parse

private def decls : List String := ["@fieldwise_init", "struct T(Movable):", "    var n: Int",
  "    def __deinit__(deinit self):", "        print(\"T\", self.n)",
  "@fieldwise_init", "struct R(Copyable, Movable):", "    var n: Int",
  "    def __deinit__(deinit self):", "        print(\"R\", self.n)",
  "def f(t: T) -> R:", "    return R(t.n)",
  "def g(t: T) raises -> R:", "    return R(t.n)",
  "@fieldwise_init", "struct W(ImplicitlyCopyable):", "    var n: Int",
  "    def __deinit__(deinit self):", "        print(\"W\", self.n)",
  "def first(ref a: W) -> ref [a] W:", "    return a"]

private def prog (ls : List String) : Option Program :=
  (parse ("\n".intercalate (decls ++ "def main() raises:" :: ls))).toOption

private def inMain (ls : List String) : Option Outcome := (prog ls).map (run · 100000)

#guard inMain ["    var v = f(T(1))"] == some (.finished ["R 1", "T 1"])
#guard inMain ["    f(T(1))"] == some (.finished ["R 1", "T 1"])
#guard inMain ["    var v = f(T(1)).copy()"] == some (.finished ["T 1", "R 1", "R 1"])
#guard inMain ["    _ = f(T(1))"] == some (.finished ["T 1", "R 1"])
#guard inMain ["    var v: R", "    v = f(T(1))"] == some (.finished ["T 1", "R 1"])
#guard inMain ["    var v = [f(T(1))]"] == some (.finished ["T 1", "R 1"])
#guard inMain ["    var v = g(T(1))"] == some (.finished ["T 1", "R 1"])
#guard inMain ["    var v = f(T(1))", "    print(v.n)"] == some (.finished ["T 1", "1", "R 1"])

-- A call that returns a reference builds no value: the bits are copied after it.
#guard inMain ["    var w = W(1)", "    var v = first(w)", "    print(2)"] == some (.finished ["W 1", "W 1", "2"])

-- The explicit program is checked as one that makes the result and then
-- destroys it.
#guard (prog ["    var v = f(T(1))"]).any fun p => (findFun (elabProgram p) "main").any fun f =>
  match f.body with
  | s :: _ => (s.unmade?.map (·.1)) == some (.var "v") && (unmoveBlock [s]).length == 2
  | [] => false

end MojoGrimoireTest.Elab.UnreadResults
