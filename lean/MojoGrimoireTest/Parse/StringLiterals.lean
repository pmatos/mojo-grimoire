import MojoGrimoireTest.Parse.RangeProgram

/-!
Quoted literals in any expression (#238). A literal's type holds its
text, and a stored literal becomes a String. Each program here was
run on the pinned compiler, whose output or diagnostic class it
asserts; the probes of the rule are in `tests/sweep/string-literals/`.
-/

namespace MojoGrimoireTest.Parse.StringLiterals

open MojoGrimoire.Parse MojoGrimoireTest.Parse.RangeProgram

/-- A function that appends to a String it may change. -/
private def mutString : List String := ["def m(mut s: String):", "    s += \"x\""]

-- A stored literal is a String, in a `var` and in a `ref`.
#guard prints ["var s = \"ab\"", "s += \"c\"", "print(s)"] ["abc"]
#guard prints ["ref r = \"ab\"", "r += \"c\"", "print(r)"] ["abc"]
#guard prints ["var s = String(\"x\")", "print(s == \"x\", s + \"y\", \"y\" + s)"]
  ["True xy yx"]

-- An explicit copy keeps the literal type, which holds the text.
#guard rejects ["var c = \"ab\".copy()", "c = \"cd\""] "typeMismatch"
#guard rejects ["var c = \"ab\".copy()", "m(c)"] "typeMismatch" mutString

-- Operators and the methods that a literal shares with a String.
#guard prints ["print(\"ab\" + \"cd\", \"a\" < \"b\", \"ab\".upper())"] ["abcd True AB"]
#guard prints ["print(\"\" or \"b\", \"a\" and \"\")"] ["b "]
#guard prints ["print((\"a\" + \"b\").upper())"] ["AB"]
#guard rejects ["print(\"a\" + 1)"] "noMatchingMethod"
#guard rejects ["print(\"a\" - \"b\")"] "missingMethod"

-- A name that the literal lacks, a bound method, a length and an index.
#guard rejects ["print(\"ab\".replace(\"a\", \"b\"))"] "unknownAttribute"
#guard rejects ["var f = \"ab\".upper"] "unsupportedBoundMethod"
#guard rejects ["print(len(\"ab\"))"] "ambiguousStringLength"
#guard rejects ["print(\"ab\"[0])"] "ambiguousStringIndex"

-- A literal is not a place, and a list literal of literals is an array.
#guard rejects ["m(\"a\")"] "immutablePlace" mutString
#guard rejects ["var xs = [\"a\", \"b\"]", "xs.append(\"c\")"] "unknownAttribute"

-- A member of a literal that the model has no operation for yet.
#guard rejects ["var s = String(1)", "print(\"ab\".find(s))"] "typeMismatch"
#guard outside ["var n = \"a,b\".as_string_slice()"] 1

/-- Two overloads of `f`, one of which takes a String. -/
private def overloads : List String :=
  ["def f(s: String):", "    print(\"S\", s)", "def f(s: Int):", "    print(\"I\", s)"]

-- A literal converts to a String wherever one is expected: an overload's
-- parameter, the elements of a list literal and a list it is compared to.
#guard prints ["f(\"a\")"] ["S a"] overloads
#guard prints ["var c = \"a\".copy()", "f(c)"] ["S a"] overloads
-- The convention of a converted literal's parameter decides no tie.
#guard rejects ["f(\"a\")"] "ambiguousCall"
  ["def f(x: String):", "    print(1)", "def f(var x: String):", "    print(2)"]
#guard prints ["var n = 1", "f(\"a\", n)"] ["1"]
  ["def f(x: String, y: Int):", "    print(1)", "def f(var x: String, mut y: Int):", "    print(2)"]
#guard prints ["print(len([\"a\", \"b\"]), List[String]([\"a\", \"b\"]))"] ["2 [a, b]"]
#guard prints ["var l: List[String] = [\"a\", \"b\"]", "print(l == [\"a\", \"b\"])"] ["True"]

-- A copy and a sum of literals stay literals however they nest, also in
-- a `ref`, which holds a String only for a literal that is no copy.
#guard prints ["var c = \"ab\".copy().copy()", "c = c + \"\" + \"\"", "print(c)"] ["ab"]
#guard rejects ["var c = \"ab\".copy().copy()", "c = String(1)"] "typeMismatch"
#guard rejects ["ref r = \"ab\".copy()", "r = \"cd\""] "typeMismatch"

-- A variable of a literal type has the String diagnostics of a literal.
#guard rejects ["var c = \"ab\".copy()", "c[0] = \"x\""] "ambiguousStringIndex"
#guard rejects ["print(\"ab\".upper)"] "typeMismatch"

-- An operator's result has members, and the one element of a number, and
-- that of literals cannot be transferred.
#guard rejects ["var a = 1", "print((a + 2).foo)"] "unknownAttribute"
#guard rejects ["var a = 1", "(a + 2).x = 3"] "unknownAttribute"
#guard rejects ["var a = 1", "(a + 2).x += 3"] "unknownAttribute"
#guard prints ["var a = 1", "print((1 + 2)[0], (-2.5)[0], (a + 1)[0], (~a)[a - 1])"] ["3 -2.5 2 -2"]
#guard rejects ["print((not True)[0])"] "notAList"
#guard rejects ["var y = (1 + 2)^"] "transferFromConstant"

end MojoGrimoireTest.Parse.StringLiterals
