import MojoGrimoireTest.Parse.RangeProgram

/-!
The members of a stored String that the model has no operation for yet
are outside the subset (#243); those it has run (#238). A name that
String lacks stays an error.
-/

namespace MojoGrimoireTest.Parse.StringMembers

open MojoGrimoireTest.Parse.RangeProgram

#guard outside ["var s = String(12)", "s.resize(8)"] 2
#guard prints ["var s = String(12)", "print(s.find(String(2)))"] ["1"]
#guard prints ["var s = String(12)", "print(s.strip())"] ["12"]
#guard rejects ["var s = String(12)", "print(s.codepoints())"] "notPrintable"
-- A method named without a call is rejected whether or not the model
-- runs it: a closure, or a reference to an overloaded declaration.
#guard rejects ["var s = String(12)", "var f = s.find"] "unsupportedBoundMethod"
#guard rejects ["var s = String(12)", "var f = s.strip"] "ambiguousCall"
#guard rejects ["var s = String(12)", "_ = s.__eq__"] "ambiguousCall"
#guard rejects ["var f = \"ab\".strip"] "unsupportedBoundMethod"
#guard rejects ["var f = \"ab\".split"] "ambiguousCall"
#guard rejects ["var s = String(12)", "print(s.find)"] "typeMismatch"
#guard prints ["var s = String(12)", "var f = s.digits", "print(f)"] ["0123456789"]
-- The type gives the numbers of `String`, which are no places and cannot be called.
#guard prints ["var s = String(12)", "print(s.INLINE_CAPACITY, String._inline_capacity, s._niche_flags)"]
  ["23 23 -4611686018427387904"]
#guard rejects ["var s = String(12)", "s.INLINE_CAPACITY = 3"] "immutablePlace"
#guard rejects ["var s = String(12)", "print(s.INLINE_CAPACITY())"] "missingMethod"
#guard rejects ["print(\"ab\".INLINE_CAPACITY)"] "unknownAttribute"
#guard rejects ["var s = String(12)", "var o = s._InteriorOrigin"] "notMaterializable"
#guard rejects ["var s = String(12)", "var o = s.ConversionToPythonErrorType"] "typeAsValue"
-- The member `value` of a literal is a value without attributes.
#guard prints ["var v = \"ab\".value", "var w = v^", "_ = v", "_ = w", "print(1)"] ["1"]
#guard rejects ["print(\"ab\".value)"] "notPrintable"
#guard rejects ["var v = \"ab\".value", "_ = v.copy()"] "unknownAttribute"
#guard rejects ["_ = \"ab\"._From()"] "noMatchingInit"
#guard prints ["print(\"ab\".__unsafe_is_trivially_copyable)"] ["True"]
-- `replace` runs on a String; a literal lacks it.
#guard prints ["var s = String(\"aaa\")", "print(s.replace(\"aa\", \"x\"), s.replace(\"\", \"-\"))"]
  ["xa -a-a-a"]
#guard rejects ["var s = \"ab\".copy()", "print(s.replace(\"a\", \"c\"))"] "unknownAttribute"
#guard rejects ["print(String(\"ab\").replace(1, \"c\"))"] "typeMismatch"
-- `join` and `format` write their arguments; a literal's template is
-- checked when its function is instantiated, and a String's raises.
#guard prints ["var xs = [1, 2]", "print(\",\".join(xs), \"{1}{0!r}\".format(\"a\", 2))"]
  ["1,2 2'a'"]
#guard prints ["print(String(12).join([String(1), String(2)]))"] ["1122"]
#guard rejects ["print(\"{}{}\".format(1))"] "violatedConstraint"
#guard rejects ["print(String(\"{}\").format(1))"] "raisingCall"
#guard rejects ["print(\",\".join([[1], [2]]))"] "typeMismatch"
#guard rejects ["print(\",\".join())"] "arityMismatch"
#guard rejects ["print(\"{}\".format(None))"] "notPrintable"

-- The counts, the case and digit tests, repetition and padding run
-- (#238).
#guard prints ["var s = String(12)", "print(s * 2, s.__mul__(0), \"ab\" * -1)"] ["1212  "]
#guard prints ["var xs = [String(1)]", "print(xs[0].count(String(1)))"] ["1"]
#guard prints ["print(\"aaaa\".count(\"aa\"), \"é\".count(\"\"), \"é€a\".count_codepoints())"]
  ["2 3 3"]
#guard prints ["print(\"AB1\".isupper(), \"ǅ\".isupper(), \"ǅ\".islower(), \"ß\".islower(), \"Ⅷ\".isupper())"]
  ["True False False True True"]
#guard prints ["print(\"12\".is_ascii_digit(), \"\".is_ascii_digit(), \"1a\".is_ascii_digit())"]
  ["True False False"]
#guard prints ["print(\"[\" + \"ab\".ascii_center(5, \"-\") + \"]\", \"é\".ascii_rjust(3, \"xy\"), \"ab\".ascii_ljust(3) + \"|\")"]
  ["[-ab--] xé ab |"]
#guard result ["print(\"ab\".ascii_rjust(3, \"\"))"] == some (.failed .indexOutOfBounds [])
#guard prints ["print(\"abc\".ascii_rjust(2, \"\"))"] ["abc"]
-- The fill has a literal type. Padding with one that starts with a byte
-- past ASCII would give text that is not UTF-8, which is outside the
-- subset, however the fill is written.
#guard rejects ["var f = String(\"*\")", "print(\"ab\".ascii_rjust(4, f))"] "typeMismatch"
#guard prints ["var f = \"*\".copy()", "print(\"ab\".ascii_rjust(4, f))"] ["**ab"]
#guard result ["print(\"ab\".ascii_rjust(4, \"é\"))"] ==
  some (.outside "a fill that does not start with an ASCII character" [])
#guard result ["print(1)", "print(\"ab\".ascii_rjust(4, \"é\".copy()))"] ==
  some (.outside "a fill that does not start with an ASCII character" ["1"])
#guard prints ["print(\"ab\".ascii_rjust(2, \"é\"))"] ["ab"]
-- Repetition or padding of more bytes than the fuel left stops the run.
#guard result ["print(\"ab\" * 100000)"] == some (.failed .outOfFuel [])
#guard result ["print(\"ab\".ascii_ljust(100000))"] == some (.failed .outOfFuel [])
-- Only the operator of a literal is overloaded; a named call has one
-- candidate. An open list literal repeats text as an `Int`.
#guard rejects ["print(\"ab\" * True)"] "noMatchingMethod"
#guard rejects ["print(\"ab\".__mul__(True))"] "typeMismatch"
#guard rejects ["print(\"ab\".__add__(1))"] "typeMismatch"
#guard rejects ["var s = String(1)", "print(\"ab\".__add__(s))"] "typeMismatch"
#guard prints ["var s = String(1)", "print(\"ab\" + s, \"ab\".__add__(\"c\"))"] ["ab1 abc"]
#guard prints ["print((\"\" * 100000).byte_length())"] ["0"]
#guard rejects ["print(\"ab\".__eq__())"] "arityMismatch"
#guard rejects ["print(\"ab\" == 1)"] "noMatchingMethod"
#guard rejects ["var s = String(12)", "print(s * True)"] "typeMismatch"
#guard prints ["print(String(\"ab\") * [2], \"ab\" * [2])"] ["abab abab"]
#guard rejects ["print(2 * \"ab\")"] "noMatchingMethod"
#guard rejects ["print(\"ab\".count(1))"] "typeMismatch"

-- A modelled member, or one that String lacks, is checked as usual.
#guard prints ["var s = String(12)", "print(s.upper(), s + s)"] ["12 1212"]
#guard rejects ["var s = String(12)", "print(s.nosuch())"] "unknownAttribute"
#guard rejects ["var s = String(12)", "s *= 2"] "missingMethod"
#guard rejects ["var s = String(12)", "s.__imul__(2)"] "unknownAttribute"
#guard rejects ["f(String(12))"] "immutablePlace" ["def f(s: String):", "    s *= 2"]
#guard rejects ["var s = String(12)", "var f = s.upper"] "unsupportedBoundMethod"

-- A struct member of the same name is the struct's own.
#guard prints ["var w = W(3)", "print(w.find())"] ["3"]
  ["@fieldwise_init", "struct W(Copyable):", "    var n: Int",
   "    def find(self) -> Int:", "        return self.n"]

end MojoGrimoireTest.Parse.StringMembers
