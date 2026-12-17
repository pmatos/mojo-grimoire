import MojoGrimoireTest.Parse.RangeProgram

/-!
References to String places, returned references and computed values
(#238). Include the result of a writable conversion in each direction.
-/

namespace MojoGrimoireTest.Parse.StringReferences

open MojoGrimoireTest.Parse.RangeProgram

private def append (rhs expect : String) (before : List String := []) : Bool :=
  prints ["var s = String(12)", "ref t = " ++ rhs, "t += String(9)", "print(t, s)"] [expect] before

private def share := ["def share(ref s: String) -> ref[s] String:", "    return s"]

-- A reference to a place, including a borrowed transfer, aliases the original.
#guard append "s" "129 129"
#guard append "s^" "129 129"
#guard append "share(s)" "129 129" share
#guard prints ["var s = String(12)", "var xs = [s]", "ref t = xs[0]", "t += String(9)",
  "print(t, s, xs)"] ["129 12 [129]"]

-- A reference returned in the left operand can designate the destination.
private def sumInPlace (rhs : String) : List String :=
  ["var s = String(12)", "var t = String(34)", "s = " ++ rhs, "print(s, t)"]

#guard prints (sumInPlace "share(s) + s") ["1212 34"] share
#guard prints (sumInPlace "share(s) + share(s)") ["1212 34"] share
#guard prints (sumInPlace "share(s) + share(t)") ["1234 34"] share
#guard prints (sumInPlace "String(t + share(s))") ["3412 34"] share
#guard rejects (sumInPlace "share(t) + s") "argumentExclusivity" share
#guard rejects (sumInPlace "t + share(s)") "argumentExclusivity" share
#guard rejects (sumInPlace "share(s).copy() + s") "argumentExclusivity" share

-- Different fields have distinct origins. Numeric indices into the
-- same collection share the origin of its elements.
private def words := ["@fieldwise_init", "struct Words:", "    var left: String",
  "    var right: String"]

private def fields (rhs : String) : List String :=
  ["var w = Words(String(12), String(34))", "w.left = " ++ rhs, "print(w.left, w.right)"]

#guard prints (fields "share(w.left) + w.left") ["1212 34"] (words ++ share)
#guard rejects (fields "share(w.right) + w.left") "argumentExclusivity" (words ++ share)
#guard rejects (fields "w.right + share(w.left)") "argumentExclusivity" (words ++ share)

-- A result borrowed from an enclosing owner has that owner's origin.
private def ownerRef := words ++ ["def selected(ref w: Words) -> ref[w] String:",
  "    return w.right"]

#guard prints (fields "selected(w) + w.left") ["3412 34"] ownerRef
#guard prints (fields "w.right + selected(w)") ["3434 34"] ownerRef
#guard prints (fields "selected(w).copy() + selected(w)") ["3434 34"] ownerRef
#guard rejects (fields "selected(w).copy() + w.left") "argumentExclusivity" ownerRef
#guard rejects ("var v = Words(String(56), String(78))" :: fields "selected(v) + w.left")
  "argumentExclusivity" ownerRef

private def elements (ty rhs : String) : List String :=
  ["var w: " ++ ty ++ " = [String(12), String(34)]",
    "var v: " ++ ty ++ " = [String(56), String(78)]", "var i = 1",
    "w[0] = " ++ rhs, "print(w[0], w[1])"]

private def indexed (ty : String) : Bool :=
  prints (elements ty "w[i] + w[0]") ["3412 34"] &&
  prints (elements ty "share(w[1]) + w[0]") ["3412 34"] share &&
  prints (elements ty "w[1] + share(w[0])") ["3412 34"] share &&
  rejects (elements ty "w[1].copy() + w[0]") "argumentExclusivity" &&
  rejects (elements ty "v[1] + w[1]") "argumentExclusivity"

#guard indexed "Array[String, 2]"
#guard indexed "List[String]"

-- A computed String has a separate mutable slot.
#guard append "String(7)" "79 12"
#guard append "s.copy()" "129 12"
#guard append "s.upper()" "129 12"
#guard append "s + s" "12129 12"
#guard append "s or String(9)" "129 12"
private def text := ["def text(s: String) -> String:", "    return s"]
#guard append "text(s)" "129 12" text
#guard prints ["var s = String(12)", "var f = text", "ref t = f(s)", "t += String(9)",
  "print(t, s)"] ["129 12"] text

-- Conversion gives a mutable Int temporary. A predicate or byte count does not.
#guard prints ["var s = String(12)", "ref n = Int(s)", "n += 1", "print(n, s)"] ["13 12"] [] true
#guard prints ["var s = String(12)", "ref n = s.__int__()", "n += 1", "print(n, s)"] ["13 12"] [] true

private def badBinding (rhs kind : String) : Bool :=
  rejects ["var s = String(12)", "ref t = " ++ rhs, "print(t, s)"] kind

#guard badBinding "Int(s)" "raisingCall"
#guard badBinding "Bool(s)" "escapingReference"
#guard badBinding "not s" "escapingReference"
#guard badBinding "not not s" "escapingReference"
#guard badBinding "not s.startswith(s)" "escapingReference"
#guard badBinding "s or False" "escapingReference"
#guard badBinding "False or s" "escapingReference"
#guard badBinding "s and 4" "escapingReference"
#guard badBinding "s.byte_length() or 0" "escapingReference"
#guard badBinding "s.endswith(s) and False" "escapingReference"
#guard badBinding "s != String(3)" "escapingReference"
#guard badBinding "s.byte_length()" "escapingReference"
#guard badBinding "s.startswith(s)" "escapingReference"
#guard badBinding "s.endswith(1)" "typeMismatch"
#guard badBinding "String(None)" "noMatchingInit"
#guard badBinding "len(s, 1)" "noMatchingInit"
#guard badBinding "len(s)" "ambiguousStringLength"
#guard badBinding "s.__len__()" "ambiguousStringLength"
#guard badBinding "s.__getitem__(0)" "ambiguousStringIndex"
#guard badBinding "s[0:1]" "ambiguousStringSlice"

end MojoGrimoireTest.Parse.StringReferences
