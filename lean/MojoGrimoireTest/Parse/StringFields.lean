import MojoGrimoireTest.Parse.RangeProgram

/-!
Fieldwise String initialization interleaves copies and getters (#238).
The receiver's final use also fixes where its destructor runs.
-/

namespace MojoGrimoireTest.Parse.StringFields

open MojoGrimoireTest.Parse.RangeProgram

private def readoutWith (before : List String) :=
  ["@fieldwise_init", "struct Readout(Movable):", "    var text: String",
    "    def __getitem__(mut self, i: Int) -> Int:"] ++ before ++
  ["        self.text += String(9)", "        return i",
    "    def __setitem__(mut self, i: Int, v: Int):", "        self.text = String(v)"]

private def readout := readoutWith []

private def snapshot := ["@fieldwise_init", "struct Snapshot(Movable):",
  "    var before: String", "    var index: Int", "    var after: String"]

-- Ordinary calls in argument expressions run before any of the field copies.
#guard prints ["var r = Readout(String(12))", "var p = Snapshot(r.text, change(r), r.text)",
  "print(p.before, p.index, p.after, r.text)"] ["127 3 127 127"]
  (readout ++ ["def change(mut r: Readout) -> Int:", "    r.text += String(7)",
    "    return 3"] ++ snapshot)

-- The first copy precedes the getter and the second sees its mutation.
#guard prints ["var r = Readout(String(12))", "var p = Snapshot(r.text, r[3], r.text)",
  "print(p.before, p.index, p.after, r.text)"] ["12 3 129 129"] (readout ++ snapshot)

-- A borrowing argument still reads the place after the getter.
#guard prints ["var r = Readout(String(12))", "print(r.text, r[0], r.text)"] ["129 0 129"] readout
#guard prints ["var r = Readout(String(12))", "print(String(r.text, r[0]), r.text)"]
  ["1290 129"] readout
#guard prints ["var r = Readout(String(12))", "show(r.text, r[0])", "print(r.text)"]
  ["129 0", "129"] (readout ++ ["def show(s: String, k: Int):", "    print(s, k)"])
#guard prints ["var r = Readout(String(12))", "show(r.text, r[0])", "print(r.text)"]
  ["12 0", "129"] (readout ++ ["def show(var s: String, k: Int):", "    print(s, k)"])

private def owner := ["@fieldwise_init", "struct Owner(Movable):", "    var text: String",
  "    def __getitem__(mut self, i: Int) -> String:", "        print(\"get\", self.text, i)",
  "        self.text += String(9)", "        return self.text + String(i)",
  "    def __setitem__(mut self, i: Int, v: String):", "        self.text = v",
  "    def __deinit__(deinit self):", "        print(\"end\", self.text)",
  "@fieldwise_init", "struct Pair(Movable):", "    var first: String", "    var second: String"]

private def pair (args : String) (out : List String) : Bool :=
  prints ["var a = Owner(String(12))", "var b = Owner(String(34))",
    "var p = Pair(" ++ args ++ ")", "print(p.first, p.second)"] out owner

-- A final copy releases the first owner before a later independent getter.
#guard pair "a.text, b[1]" ["end 12", "get 34 1", "end 349", "12 3491"]
#guard pair "b[1], a.text" ["get 34 1", "end 349", "end 12", "3491 12"]

-- A getter using the same owner keeps that owner alive through the read.
#guard prints ["var a = Owner(String(12))", "var p = Pair(a.text, a[1])",
  "print(p.first, p.second)"] ["get 12 1", "end 129", "12 1291"] owner
#guard prints ["var a = Owner(String(12))", "var p = Pair(a[1], a.text)",
  "print(p.first, p.second)"] ["get 12 1", "end 129", "1291 129"] owner

-- A getter inside a literal participates in the same order. Only the
-- last copy of the other owner can release it before the next getter.
private def observed := readoutWith ["        print(\"get\", self.text, i)"] ++
  ["    def __deinit__(deinit self):", "        print(\"end\", self.text)",
    "@fieldwise_init", "struct Packet(Movable):"]

#guard prints ["var r = Readout(String(12))", "var p = Packet([r[2]], r.text, [r[3]])",
  "print(p.left[0], p.text, p.right[0])"] ["get 12 2", "get 129 3", "end 1299", "2 129 3"]
  (observed ++ ["    var left: Array[Int, 1]", "    var text: String",
    "    var right: Array[Int, 1]"])

#guard prints ["var r = Readout(String(12))", "var a = Readout(String(34))",
  "var p = Packet(a.text, [r[3]], a.text, r[4])", "print(p.left, p.first[0], p.right, p.last)"]
  ["get 12 3", "end 34", "get 129 4", "end 1299", "34 3 34 4"]
  (observed ++ ["    var left: String", "    var first: Array[Int, 1]",
    "    var right: String", "    var last: Int"])

-- Both the field and the list element have been copied when the getter mutates r.
#guard prints ["var r = Readout(String(12))", "var p = Packet(r.text, [r.text], r[4])",
  "print(p.text, p.words[0], p.index)"] ["get 12 4", "end 129", "12 12 4"]
  (observed ++ ["    var text: String", "    var words: List[String]", "    var index: Int"])

end MojoGrimoireTest.Parse.StringFields
