import MojoGrimoire.Driver.Main

/-!
Tests of the names that a program of one file declares again (#1597): which
programs are read like those of several files, and what each use then means
(point 6 of `tests/sweep/names/README.md`).
-/

namespace MojoGrimoireTest.Driver.OwnNames

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp MojoGrimoire.Driver

private def text (ls : List String) : String := "\n".intercalate ls

/-- What the program of the lines `ls` prints, or the class of its first
error. -/
private def result (ls : List String) : Except String (List String) :=
  let named (j : JoinedFiles) (r : Rejection) : String :=
    match (unknownName r.error).bind j.errorOf with
    | some e => if e.kind == .duplicate then "duplicate" else CheckError.className r.error
    | none => CheckError.className r.error
  match joinFiles ⟨[(["main"], .file (text ls))], ["main"]⟩ with
  | .error e => .error e.message
  | .ok j => match j.parse with
    | .error (.rejected r) => .error (named j r)
    | .error _ => .error "outside"
    | .ok prog => match run prog 1000 with
      | .finished out => .ok out
      | .rejected r => .error (named j r)
      | _ => .error "stopped"

-- A program that declares no name again is read as one file.
#guard !needsOwnNames (fileItems (text ["def f[n: Int](x: Int):", "    print(x)", "def main():", "    var x = 1", "    f[2](x)"]))
#guard [["def len(): pass"], ["def f():", "    comptime Int = Bool"], ["def f[Int: Copyable](): pass"],
    ["struct T: pass", "def f[T: Copyable](): pass"], ["def f[n: Int]():", "    var n = 1"],
    ["struct A: pass", "struct A: pass", "x = 1"]].all fun ls => needsOwnNames (fileItems (text ls))

private def prints (ls out : List String) : Bool := (result ls).toOption == some out

private def fails (ls : List String) (error : String) : Bool :=
  match result ls with
  | .error e => e == error
  | .ok _ => false

-- A function of the file hides that of the prelude, and a local constant or a
-- parameter in brackets the type.
#guard prints ["def len() -> Int:", "    return 4", "def main():", "    print(len())"] ["4"]
#guard prints ["def main():", "    var x: Int = 3", "    comptime Int = Bool", "    var y: Int = True", "    print(x, y)"]
  ["3 True"]
#guard prints ["def g[Bool: Int]():", "    print(Bool + 1)", "def main():", "    g[4]()"] ["5"]
#guard prints ["def len() -> Int:", "    return 1", "def main():", "    var xs = [1, 2]",
  "    for xs[len()] in range(3):", "        pass", "    print(xs[1])"] ["2"]

-- A parameter in brackets is declared again only in a block of the body.
#guard fails ["def g[n: Int]():", "    var n = 3", "def main():", "    g[1]()"] "duplicate"
#guard fails ["def g[n: Int]():", "    var n = nope", "def main():", "    g[1]()"] "unknownVariable"
#guard fails ["def g[n: Int]():", "    comptime n = nope", "def main():", "    g[1]()"] "duplicate"
#guard fails ["def main():", "    var len = 3", "    comptime len = 4"] "duplicate"
#guard prints ["def g[n: Int]():", "    if n == 1:", "        var n = 3", "        print(n)", "    print(n)",
  "def main():", "    g[1]()"] ["3", "1"]
#guard fails ["struct S[n: Int]:", "    @staticmethod", "    def m(k: Int):", "        var n = 4", "def main():",
  "    S[1].m(2)"] "duplicate"

end MojoGrimoireTest.Driver.OwnNames
