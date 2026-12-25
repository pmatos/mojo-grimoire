import MojoGrimoire.Driver.Main

/-!
Tests of the syntax errors of programs of several files (#1817): the file and
the line of the first one, as the compiler gives them
(docs/decisions/conformance-parse-files.md, `tests/parse/files.cases.json`).
The files are given as texts, so nothing is read from disk.
-/

namespace MojoGrimoireTest.Driver.FilesSyntax

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp MojoGrimoire.Driver

/-- The file and the line of the syntax error of the program of the files
`fs`, each its path without `.mojo` and its lines, the main file first. -/
private def syntaxError (fs : List (String × List String)) : Option (String × Nat) :=
  let path (p : String) : List Name := p.splitOn "/"
  let dirs := fs.flatMap fun (p, _) => (List.range ((path p).length - 1)).map fun k => (path p).take (k + 1)
  let nodes := fs.map (fun (p, ls) => (path p, FileNode.file ("\n".intercalate ls))) ++ dirs.eraseDups.map (·, .directory)
  match joinFiles ⟨nodes, ["main"]⟩ with
  | .error e => if e.kind == .syntax then some (showFile e.file, e.line) else none
  | .ok j =>
    let named (r : Rejection) := ((unknownName r.error).bind j.errorOf).bind fun e =>
      if e.kind == .syntax then some (showFile e.file, e.line) else none
    match j.parse with
    | .error (.syntax e) => let (file, line) := j.place e.line; some (showFile file, line)
    | .error (.rejected r) => named r
    | .error _ => none
    | .ok prog => match run prog 1000 with
      | .rejected r => named r
      | _ => none

private def errorIn (fs : List (String × List String)) (file : String) (line : Nat) : Bool :=
  syntaxError fs == some (file, line)

private def f : List String := ["def f():", "    print(1)"]
private def star : List String := ["from a import *", "def main():", "    pass"]
private def named : List String := ["from a import f", "def main():", "    pass"]
private def inside : List String := ["def main():", "    from a import f", "    print(1)"]

-- A line that starts no declaration, in each file that is read.
#guard errorIn [("main", star), ("a", "x = 1" :: f)] "a.mojo" 1
#guard ["var x = 1", "if True: pass", "comptime if True: pass", "f()"].all fun l =>
  errorIn [("main", named), ("a", f ++ [l])] "a.mojo" 3
#guard errorIn [("main", ["from p.a import f", "def main():", "    f()"]), ("p/__init__", ["x y z"]), ("p/a", f)]
  "p/__init__.mojo" 1
#guard errorIn [("main", star), ("a", ["print(n2)"])] "a.mojo" 1
#guard errorIn [("main", inside), ("a", "print(1)" :: f)] "a.mojo" 1
#guard errorIn [("main", ["from nope import *", "print(1)", "def main(): pass"])] "main.mojo" 2

-- An error inside a declaration counts only when the program needs it, but
-- for one of the text.
#guard errorIn [("main", named), ("a", ["def f():", "    print(1 +)"])] "a.mojo" 2
#guard syntaxError [("main", named), ("a", ["def h():", "    print(1 +)"] ++ f)] == none
#guard errorIn [("main", named), ("a", ["def h():", "    print($)"] ++ f)] "a.mojo" 2
#guard errorIn [("main", named), ("a", ["def h():", "    print(\"a)"] ++ f)] "a.mojo" 2

-- A declaration or an import with no name.
#guard ["def 4(): pass", "comptime 4 = 3", "import 4", "from b import 4"].all fun l =>
  errorIn [("main", named), ("a", l :: f)] "a.mojo" 1

-- The first line sets the column of the file.
#guard errorIn [("main", named), ("a", ["  def h():", "    print(1)"] ++ f)] "a.mojo" 3
#guard syntaxError [("main", named), ("a", f.map ("  " ++ ·))] == none
#guard (firstFileError (lexAll "  import std.math as z\n  def main():\n    pass\ndef g(): pass")).map (·.line) == some 4

-- Imports that the grammar lacks.
private def wrongImports : List String :=
  ["from a import ()", "from a import f,", "from a import (*)", "from a import * as b", "from a import *, f",
   "import (a, b)", "import match", "import .a"]
#guard wrongImports.all fun l => errorIn [("main", [l, "def main():", "    pass"]), ("a", f), ("b", f)] "main.mojo" 1

end MojoGrimoireTest.Driver.FilesSyntax
