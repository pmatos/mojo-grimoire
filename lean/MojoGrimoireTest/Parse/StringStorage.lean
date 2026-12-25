import MojoGrimoireTest.Parse.RangeProgram

/-!
Stored String values and their expressions (#238). Keep the source
round trip distinct from running an inferred, checked program.
-/

namespace MojoGrimoireTest.Parse.StringStorage

open MojoGrimoireTest.Parse.RangeProgram

-- A String has a value only after initialization. Empty text is a value.
#guard prints ["var s: String", "s = String()", "print(s.byte_length(), s)"] ["0 "]
#guard rejects ["var s: String", "print(s)"] "uninitializedUse"
#guard rejects ["var s: String = 4", "print(s)"] "typeMismatch"
#guard rejects ["print(String(None))"] "noMatchingInit"
#guard rejects ["var v = String(None)", "print(v)"] "noMatchingInit"
#guard rejects ["print(String(None, missing))"] "unknownVariable"
#guard rejects ["print(String(missing, None))"] "unknownVariable"
#guard rejects ["print(String(print(1)))"] "noMatchingInit"
#guard rejects ["print(String([]))"] "noMatchingInit"
#guard prints ["var k = 6", "print(String(k[0]))"] ["6"]
#guard prints ["var s = String(1, True, 2, False)", "print(s, s.byte_length())"] ["1True2False 11"]
#guard prints ["var t = String(7)", "if t: print(1)", "if not String(): print(2)",
  "print(Bool(t), Bool(String()))"] ["1", "2", "True False"]
#guard prints ["var x = String(11)", "var y = String(9)",
  "print(x < y, x > y, x <= y, x >= y, x != y, x == y)"] ["True False True False True False"]
#guard rejects ["var s = String(7)", "print(s == 7)"] "noMatchingMethod"
#guard rejects ["var s = String(7)", "print(s + 3)"] "typeMismatch"
#guard rejects ["var s = String(7)", "print(3 + s)"] "noMatchingMethod"

-- Calls on places and computed receivers. A method result can be the next receiver.
#guard roundTrip ["print(String(False).upper().lower().byte_length())"]
#guard prints ["print(String(False).upper().lower().byte_length(), String(42).startswith(String(4)))"]
  ["5 True"]
#guard prints ["var s = String(11211)", "print(s.startswith(String(11)), s.endswith(String(11)),",
  "      s.startswith(String(21), 2), s.endswith(String(21), 1, 4))"] ["True True True True"]
#guard prints ["var s = String(True)", "print(s, s.lower(), s.upper(), s)"] ["True true TRUE True"]
#guard rejects ["var s = String(71)", "print(s.startswith(3))"] "typeMismatch"
#guard rejects ["var s = String(71)", "print(s.startswith())"] "arityMismatch"
#guard rejects ["var s = String(71)", "print(s.endswith(String(), 0, 1, 2))"] "arityMismatch"
#guard rejects ["var s = String(71)", "print(s.byte_length(1))"] "arityMismatch"
#guard rejects ["var s = String(71)", "print(s.missing)"] "unknownAttribute"

-- Text obtained from an error message can contain non-ASCII scalars.
#guard prints ["var s = String(Error(\"Straße αΣ\"))",
  "print(s, s.byte_length(), s.upper(), s.lower())"] ["Straße αΣ 12 STRASSE ΑΣ straße ασ"]

-- A String has the three flags of its type, which are constants (#977, #982). A call
-- of one is outside the subset.
#guard prints ["var s = String(12)", "print(s.__unsafe_is_trivially_copyable)"] ["False"]
#guard outside ["var s = String(12)", "s.__unsafe_is_trivially_movable()"] 2
#guard rejects ["var s = String(12)", "s.__unsafe_is_trivially_deinitable = True"] "immutablePlace"
#guard rejects ["var s = String(12)", "print(s.__copy_ctor_is_trivial)"] "unknownAttribute"

-- Computed, borrowed and owned values.
#guard prints ["var x = String(7)", "var y = x", "y += String(3)", "print(x, y)"] ["7 73"]
#guard prints ["var x = String(3)", "ref y = x", "y += String(9)", "print(x, y)"] ["39 39"]
#guard prints ["var s = String(12)", "s += s.copy()", "print(s)"] ["1212"]
#guard prints ["var s = String(12)", "s = s + s", "print(s)"] ["1212"]
#guard rejects ["var s = String(42)", "s += s", "print(s)"] "argumentExclusivity"
#guard rejects ["var s = String(12)", "var t = String(3)", "s = t + s"] "argumentExclusivity"
#guard rejects ["var s = String(12)", "s = s.copy() + s"] "argumentExclusivity"
#guard rejects ["var s = String(71)", "var x = s^", "print(s, x)"] "uninitializedUse"
#guard prints ["var h = Holder(String(2))", "h.value += String(3)",
  "print(h.value, h.value.byte_length())"] ["23 2"]
  ["@fieldwise_init", "struct Holder:", "    var value: String"]
#guard prints ["var x = String(2)", "printOne(x)", "print(x)", "printOne(x^)"] ["21", "2", "21"]
  ["def printOne(var s: String):", "    s += String(1)", "    print(s)"]
#guard rejects ["change(String(3))"] "immutablePlace" ["def change(s: String):", "    s += String(9)"]

-- Lists count slots, not the number of characters. Copies keep independent elements.
#guard prints ["var xs = List[String]()", "xs.reserve(9)", "xs.append(String(42))",
  "print(xs[0].byte_length(), xs.byte_length(), xs.capacity())"] ["2 24 9"]
#guard prints ["var xs: List[String] = [String(23), String(7)]", "var ys = xs.copy()",
  "ys[1] += String(3)", "print(xs, ys)"] ["[23, 7] [23, 73]"]
#guard prints ["var a: List[String] = [String(7)]", "var b = a.copy()",
  "print(a == b, a != b)"] ["True False"]
#guard prints ["var x = [String(7), String(35)]", "print(x, x[1].byte_length())"] ["[7, 35] 2"]
#guard rejects ["var s = String(1)", "var xs = List[Int](range(s))"] "noMatchingInit"

#guard prints ["var s = String(12)", "var xs = List[String]([s])", "print(xs)"] ["[12]"]
#guard rejects ["var s = String(12)", "var xs = List[String](s)", "print(xs)"] "noMatchingInit"

private def registerField (trait : String) : Bool :=
  rejects ["var h = Holder(String(12))", "print(h.text)"] "traitConformance"
    ["@fieldwise_init", "struct Holder(" ++ trait ++ "):", "    var text: String"]

#guard registerField "RegisterPassable"
#guard registerField "TrivialRegisterPassable"

-- A String can hide a collection name. In a type position the index
-- must resolve before deciding whether its unit is ambiguous.
private def hiddenList (ty kind : String) : Bool :=
  rejects ["var List = String(12)", "var i = 1", "var x: " ++ ty] kind

#guard hiddenList "List[i]" "ambiguousStringIndex"
#guard hiddenList "List[1 + 1]" "ambiguousStringIndex"
#guard hiddenList "List[i + 1]" "valueAsType"
#guard hiddenList "List[Int]" "noMatchingMethod"
#guard hiddenList "List[True]" "noMatchingMethod"
#guard hiddenList "Array[List[1], 1]" "ambiguousStringIndex"
#guard hiddenList "Array[List[missing], 1]" "unknownVariable"
#guard rejects ["var Array = String(23)", "var x: Array[1, 1]"] "noMatchingMethod"
#guard rejects ["var List = String(12)", "var i = 1", "var Array = String(23)",
  "var x: Array[List[i], 1]"] "ambiguousStringIndex"

-- Existing declarations keep precedence over prelude calls. A String takes
-- a literal (#238).
#guard prints ["print(String(4))"] ["7"] ["def String(x: Int) -> Int:", "    return x + 3"]
#guard prints ["var s: String = String(1)", "print(s.num)"] ["1"]
  ["@fieldwise_init", "struct String:", "    var num: Int"]
#guard rejects ["var String = 4", "print(String(7))"] "missingMethod"
#guard prints ["var s = String(\"later\")", "print(s)"] ["later"]
#guard prints ["var s = String(1)", "print(s.startswith(\"x\"))"] ["False"]
#guard prints ["print(\"earlier\")", "try:", "    raise Error(\"kept\")", "except err:", "    print(err)"]
  ["earlier", "kept"]

end MojoGrimoireTest.Parse.StringStorage
