import MojoGrimoireTest.Driver.FilesSyntax

/-!
Tests of the syntax errors of extensions (#2503): the line of the first one, as the
compiler gives it (docs/decisions/conformance-parse-extensions.md, `tests/parse/extension_*.cases.json`).
-/

namespace MojoGrimoireTest.Driver.ExtensionSyntax

open MojoGrimoireTest.Driver.FilesSyntax

/-- The line of the syntax error of the program that has the lines `ls` after a struct `P` on two lines. -/
private def lineOf (ls : List String) : Option Nat :=
  (syntaxError [("main", ["struct P:", "    pass"] ++ ls ++ ["def main():", "    print(1)"])]).map (·.2)

/-- Whether a program with the extension head `head` and one method has its error on line 3. -/
private def headError (head : String) : Bool := lineOf [head, "    def f(self) -> Int: return 1"] == some 3

/-- The line of the error of an extension with the body `ls`. -/
private def bodyLine (ls : List String) : Option Nat := lineOf ("__extension P:" :: ls.map ("    " ++ ·))

-- The name and the colon.
#guard ["__extension:", "__extension 4:", "__extension \"P\":", "__extension (P):", "__extension .P:"].all headError
#guard ["__extension P", "__extension P(AnyType)", "__extension P, Q:", "__extension P -> AnyType:", "__extension P where True:"].all headError

-- The shape: an empty body, brackets, a method on the line of the colon, a decorator.
#guard [["__extension P:"], ["__extension P:", "    # a comment"], ["__extension P(AnyType):"]].all (lineOf · == some 3)
#guard ["__extension P[n: Int]:", "__extension P[Int]:", "__extension P[]:", "__extension P[T: AnyType](AnyType):"].all headError
#guard ["__extension P: def f(self): pass", "__extension P: pass; def f(self): pass"].all (lineOf [·] == some 3)
#guard lineOf ["__extension P: @staticmethod", "    def f(): pass"] == some 3
#guard ["@fieldwise_init", "@nope"].all fun d => lineOf [d, "__extension P:", "    def f(self): pass"] == some 2
#guard lineOf ["", "@nope", "", "__extension P:", "    def f(self): pass"] == some 2

-- What is no member.
#guard ["var x: Int", "var x = 1", "x: Int", "x = 1", "1 + 1", "print(1)", "f", "return", "raise Error(\"a\")"].all
  fun l => bodyLine [l] == some 4 && bodyLine ["def f(self): pass", l] == some 5
#guard ["if True:", "for i in range(3):", "while False:", "with x:", "comptime if True:", "struct Q:", "trait Q:",
  "enum Q:", "__extension P:"].all fun l => bodyLine [l, "    pass"] == some 4

-- An extension elsewhere than at file scope, or its keyword as a name.
#guard lineOf ["def g():", "    __extension P:", "        pass"] == some 4
#guard ["struct S:", "trait S:"].all fun l => lineOf [l, "    __extension P:", "        def f(self): pass"] == some 4
#guard ["def __extension(): pass", "struct __extension: pass", "trait __extension: pass", "comptime __extension = 3",
  "def g(__extension: Int): pass", "extension P: pass"].all (lineOf [·] == some 3)
#guard lineOf ["struct S:", "    def __extension(self): pass"] == none

-- The list of traits.
#guard ["P(AnyType AnyType):", "P(AnyType,, AnyType):", "P(AnyType:", "P(AnyType)):", "P(AnyType where True):"].all
  fun l => headError ("__extension " ++ l)
#guard ["P(AnyType,):", "P():"].all fun l => lineOf ["__extension " ++ l, "    pass"] == none

-- An error in a member.
#guard ["def f(self): print(1 +)", "def f(self):", "def (self): pass", "comptime K", "def f(self: ): pass"].all
  (bodyLine [·] == some 4)
#guard ["  def g(self): pass"].all fun l => bodyLine ["def f(self): pass", l] == some 5
#guard bodyLine ["comptime"] == some 5

-- Its turn among the declarations.
#guard lineOf ["__extension P:", "    var x: Int", "def g(): print(1 +)"] == some 4
#guard lineOf ["def g(): print(1 +)", "__extension P:", "    var x: Int"] == some 3

#guard bodyLine ["from std.math import sqrt"] == some 4

-- A later extension is met in the turn of the first one, or when a member of its struct is looked up.
#guard lineOf ["__extension P: pass", "def g(): print(nope)", "__extension P[n: Int]: pass"] == some 5
#guard lineOf ["__extension P: pass", "def g(): print(nope)", "__extension P:", "    var y: Int"] == some 6

-- In another file.
#guard syntaxError [("main", ["from a import P", "def main():", "    print(1)"]),
  ("a", ["struct P:", "    pass", "__extension P:", "    var y: Int"])] == some ("a.mojo", 4)

end MojoGrimoireTest.Driver.ExtensionSyntax
