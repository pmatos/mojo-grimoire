import MojoGrimoireTest.Parse.RangeProgram

/-!
Quoted literals in any expression (#238). A literal's type holds its
text, and a stored literal becomes a String. Each program here was
run on the pinned compiler, whose output or diagnostic class it
asserts; the probes of the rule are in `tests/sweep/string-literals/`.
-/

namespace MojoGrimoireTest.Parse.StringLiterals

open MojoGrimoireTest.Parse.RangeProgram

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
#guard outside ["print(\"ab\".find(\"b\"))"] 1
#guard outside ["var n = \"a,b\".split(\",\")"] 1

end MojoGrimoireTest.Parse.StringLiterals
