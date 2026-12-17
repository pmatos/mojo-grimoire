import MojoGrimoireTest.Parse.RangeProgram

/-!
String calls in the presence of mutation, exceptions and other
diagnostics (#238). A place is read after evaluating the arguments.
-/

namespace MojoGrimoireTest.Parse.StringEffects

open MojoGrimoireTest.Parse.RangeProgram

private def change := ["def change(mut x: String) -> Int:", "    x += String(9)", "    return 3"]

#guard prints ["var s = String(12)", "print(s, change(s), s)"] ["129 3 129"] change
#guard prints ["var s = String(12)", "print(String(s, change(s), s))"] ["1293129"] change
#guard prints ["var s = String(12)", "print(s + String(change(s)))"] ["1293"] change
#guard prints ["var s = String(12)", "s += String(change(s))", "print(s)"] ["1293"] change
#guard prints ["var s = String(12)", "print(s.byte_length(), change(s), s.byte_length())"]
  ["2 3 3"] change
#guard prints ["var s = String(12)", "print(change(s), s.upper(), change(s), s.lower())"]
  ["3 129 3 1299"] change
#guard prints ["var s = String(12)", "while s.byte_length() < 5:", "    _ = change(s)",
  "print(s)"] ["12999"] change

-- The assignment checks its destination first. The named method checks
-- its arguments before the receiver's mutability.
private def immutable (stmt kind : String) : Bool :=
  rejects ["update(String(1))"] kind ["def update(s: String):", "    " ++ stmt]

#guard immutable "s += missing" "immutablePlace"
#guard immutable "s.__iadd__(missing)" "unknownVariable"
#guard immutable "s += 7" "immutablePlace"

private def indexed (stmt kind : String) : Bool :=
  rejects ["var s: List[String] = [String(1)]", "update(s)"] kind
    ["def update(s: List[String]):", "    " ++ stmt]

#guard indexed "s[0] += missing" "immutablePlace"
#guard indexed "s[missing] += String(7)" "unknownVariable"

-- Both conversions can raise even when the value is known.
#guard rejects ["print(Int(String(7)))"] "raisingCall"
#guard rejects ["var s = String(7)", "print(s.__int__())"] "raisingCall"
#guard prints ["print(Int(String(7)), String(-4).__int__(), Int(String(1) + String(2)))"]
  ["7 -4 12"] [] true
#guard prints ["var s = String(False)", "try:", "    print(Int(s))", "except err:", "    print(err)",
  "print(s)"] ["String is not convertible to integer with base 10: 'False'", "False"]
#guard prints ["var s = String(42)", "try:", "    raise s", "except err:", "    print(err)",
  "print(s)"] ["42", "42"]

private def withCursor := ["var span = range(7, 0, -2)", "var cursor = iter(span)",
  "var s = String()", "try:"]
private def finish := ["except e:", "    print(e)", "print(next(cursor))"]
private def emptyMessage := "String is not convertible to integer with base 10: ''"

#guard prints (withCursor ++ ["    print(Int(s), next(cursor))"] ++ finish)
  [emptyMessage, "7"] [] true
#guard prints (withCursor ++ ["    print(next(cursor), Int(s))"] ++ finish)
  [emptyMessage, "5"] [] true

-- Three separate UTF-8 ambiguities. A bad argument or arity keeps its own diagnosis.
private def onText (stmt kind : String) : Bool := rejects ["var s = String(71)", stmt] kind

#guard onText "print(len(s))" "ambiguousStringLength"
#guard onText "print(s.__len__())" "ambiguousStringLength"
#guard onText "print(len(s, 3))" "noMatchingInit"
#guard onText "print(s[0])" "ambiguousStringIndex"
#guard onText "ref x = s[0]" "ambiguousStringIndex"
#guard onText "s[0] = String(1)" "ambiguousStringIndex"
#guard onText "print(s.__getitem__(0))" "ambiguousStringIndex"
#guard onText "print(String(3).lower().upper()[0])" "ambiguousStringIndex"
#guard onText "print(s[True])" "noMatchingMethod"
#guard onText "s[True] = String(2)" "noMatchingMethod"
#guard onText "print(s[[0]])" "noMatchingMethod"
#guard onText "s[[0]] = String(2)" "noMatchingMethod"
#guard onText "ref t = s[[0]]" "noMatchingMethod"
#guard onText "print(s[[0]:1])" "ambiguousStringSlice"
#guard onText "s[[0]:1] = String(2)" "ambiguousStringSlice"
#guard onText "print(s[[0, 1]:1])" "ambiguousStringSlice"
#guard onText "print(s[[0]:[1]])" "ambiguousStringSlice"
#guard onText "print(s[[]:1])" "noMatchingMethod"
#guard onText "print(s[[True]:1])" "noMatchingMethod"
#guard onText "print(s[[0]:False])" "noMatchingMethod"
#guard onText "print(s[[0]:1:1])" "noMatchingMethod"
#guard onText "print(s[[missing]:1])" "unknownVariable"
#guard onText "print(s.__len__(1))" "arityMismatch"
#guard onText "print(s.__getitem__())" "noMatchingMethod"
#guard onText "s.__iadd__(s)" "argumentExclusivity"
#guard onText "s.unknown_method()" "unknownAttribute"
#guard onText "print(s[False:1])" "noMatchingMethod"
#guard onText "print(s[None:1])" "ambiguousStringSlice"
#guard onText "print(s[1:None])" "ambiguousStringSlice"
#guard onText "print(s[0:1:None])" "ambiguousStringSlice"
#guard onText "print(s[:1])" "ambiguousStringSlice"
#guard onText "s[0:1] = String(7)" "ambiguousStringSlice"
#guard onText "print(s[::2])" "noMatchingMethod"
#guard onText "print(missing, s[0])" "unknownVariable"
#guard onText "print(s[0], len(s))" "ambiguousStringIndex"
#guard onText "print(len(s), missing)" "ambiguousStringLength"

-- An integer index still needs a unit when it comes from a function value.
private def key := ["def key(s: String) -> Int:", "    return s.byte_length()"]

private def indexCall (stmt kind : String) : Bool :=
  rejects ["var s = String(12)", "var f = key", stmt] kind key

#guard indexCall "print(s[key(s)])" "ambiguousStringIndex"
#guard indexCall "print(s[f(s)])" "ambiguousStringIndex"
#guard indexCall "s[f(s)] = String(2)" "ambiguousStringIndex"
#guard indexCall "ref t = s[f(s)]" "ambiguousStringIndex"
#guard indexCall "print(s.__getitem__(f(s)))" "ambiguousStringIndex"
#guard indexCall "print(s[f(s):])" "ambiguousStringSlice"
#guard onText "print(s[s.byte_length(1)])" "arityMismatch"
#guard onText "print(s[s.upper()])" "noMatchingMethod"
#guard onText "String(7).__iadd__(s)" "immutablePlace"
#guard onText "s.copy().__iadd__(String(9))" "immutablePlace"

end MojoGrimoireTest.Parse.StringEffects
