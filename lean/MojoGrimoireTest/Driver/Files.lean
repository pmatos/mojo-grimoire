import MojoGrimoire.Driver.Main

/-!
Tests of programs of several files (#1817). Each expected outcome is the
compiler's (the pinned nightly), as `tests/sweep/modules`,
`tests/sweep/modules-order` and `tests/sweep/modules-flow` record it; the
comment before a check names the probes with the same shape. Here the files
are given as texts, so nothing is read from disk.
-/

namespace MojoGrimoireTest.Driver.Files

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp MojoGrimoire.Driver

/-- What a run of a program of several files gives: its lines, the kind,
the file and the line of an error of an import, the class of another
rejection, the file and the line of a syntax error, or another way to end. -/
private inductive Result where
  | prints (lines : List String)
  | linkError (kind : LinkErrorKind) (file : String) (line : Nat)
  | rejected (className : String)
  | syntaxError (file : String) (line : Nat)
  | other
  deriving BEq

private def ofLink (e : LinkError) : Result := .linkError e.kind (showFile e.file) e.line

/-- Runs the program of the files `fs`, each its path without `.mojo` and
its lines. The first is the main file, and each directory of a path is one
of the program. -/
private def runFiles (fs : List (String × List String)) : Result :=
  let path (p : String) : List Name := p.splitOn "/"
  let dirs := fs.flatMap fun (p, _) => (List.range ((path p).length - 1)).map fun k => (path p).take (k + 1)
  let nodes := fs.map (fun (p, ls) => (path p, FileNode.file ("\n".intercalate ls))) ++ dirs.eraseDups.map (·, .directory)
  match joinFiles ⟨nodes, path (fs.head?.map (·.1) |>.getD "")⟩ with
  | .error e => ofLink e
  | .ok j =>
    let rejected (r : Rejection) : Result := match (unknownName r.error).bind j.errorOf with
      | some e => ofLink e
      | none => .rejected (CheckError.className r.error)
    match j.parse with
    | .error (.rejected r) => rejected r
    | .error (.syntax e) => let (file, line) := j.place e.line; .syntaxError (showFile file) line
    | .error _ => .other
    | .ok prog => match run prog 100000 with
      | .finished out => .prints out
      | .rejected r => rejected r
      | _ => .other

private def f (n : Nat) : List String := ["def f() -> Int:", s!"    return {n}"]

private def main (body : List String) : List String := "def main():" :: body.map ("    " ++ ·)

-- Lojok's form: `from`, with `as` and with parentheses (`docs_lojok`).
#guard runFiles [("main", ["from p.m import (", "    f, S as T,", ")"] ++ main ["print(f(), T(3).n)"]),
    ("p/__init__", []),
    ("p/m", f 1 ++ ["@fieldwise_init", "struct S:", "    var n: Int"])] == .prints ["1 3"]

-- A docstring goes with its constant, needed or not, and a constant that a
-- trait asks for is needed (`ds_both`, `ds_none_used`, `ds_trait`).
private def documented : List String :=
  ["    comptime A = 1", "    \"\"\"First.\"\"\"", "    comptime B = 2", "    \"\"\"Second.\"\"\""]
#guard runFiles [("main", "from a import P" :: main ["print(P.A)"]), ("a", "struct P:" :: documented)] ==
  .prints ["1"]
#guard runFiles [("main", "from a import P" :: main ["print(P(3).x)"]),
    ("a", ["@fieldwise_init", "struct P:", "    var x: Int"] ++ documented)] == .prints ["3"]
#guard runFiles [("main", "from a import P" :: main ["print(P.A)"]),
    ("a", ["trait T:", "    comptime A: Int", "    comptime B: Int", "struct P(T):"] ++ documented)] == .prints ["1"]
#guard runFiles [("main", "from a import P" :: main ["print(P.A)"]),
    ("a", "struct P:" :: documented ++ ["    \"\"\"Again.\"\"\""])] == .syntaxError "a.mojo" 6

-- A decorator before an import: `x as x` gives no new name, and a wrong argument of `@stable`
-- comes before every other error (`im_renamed_same`, `im_missing_then_norec`).
#guard runFiles [("main", ["@stable(recursive=True)", "from a import f as f"] ++ main ["print(f())"]), ("a", f 1)] ==
  .prints ["1"]
#guard runFiles [("main", ["from nosuch import g", "@stable(recursive=False)", "from a import f"] ++ main ["print(f())"]),
    ("a", f 1)] == .linkError .invalidDecorator "main.mojo" 2

-- `import`, `import … as` and `import *` (`imp`, `imp_as`, `star`).
#guard runFiles [("main", ["import a", "import p.m", "import p.m as x", "from b import *"] ++
      main ["print(a.f(), p.m.f(), x.f(), f())"]),
    ("a", f 1), ("p/__init__", []), ("p/m", f 2), ("b", f 3)] == .prints ["1 2 2 3"]

-- A declaration uses the names of its own file, and a printed struct shows
-- its bare name (`fn_same_name`, `prog_name_print`).
#guard runFiles [("main", ["from a import g, S", "def f() -> Int:", "    return 1"] ++ main ["print(f(), g(), S(4))"]),
    ("a", f 2 ++ ["def g() -> Int:", "    return f()", "@fieldwise_init", "struct S(Writable):", "    var n: Int"])] ==
  .prints ["1 2 S(n=4)"]

-- The name of a module is a value that `print` cannot write, that no
-- subscript and no assignment takes (`names-values`, #1597).
#guard [("print(a)", "notPrintable"), ("print(a[0])", "notAList"), ("a = 1", "immutablePlace")].all
  fun (line, error) => runFiles [("main", "import a" :: main [line]), ("a", f 1)] == .rejected error

-- A parameter and a variable hide an imported name; a member does not.
#guard runFiles [("main", ["from a import f", "struct S:", "    var f: Int", "    def __init__(out self):",
      "        self.f = f()", "def g(f: Int) -> Int:", "    return f"] ++
      main ["print(S().f, g(5))", "var f = 6", "print(f)"]), ("a", f 1)] == .prints ["1 5", "6"]

-- The last star import wins, and every file passes on the prelude
-- (`two_star`, `prelude_after`, `prelude_before`).
#guard runFiles [("main", ["from a import *", "from b import *"] ++ main ["print(f())"]), ("a", f 1), ("b", f 2)] ==
  .prints ["2"]
#guard runFiles [("main", ["from b import *", "from a import *"] ++ main ["print(f())"]), ("a", []),
    ("b", f 1 ++ ["def print(n: Int):", "    pass"])] == .prints ["1"]
#guard runFiles [("main", ["from a import *", "from b import *"] ++ main ["print(f())"]), ("a", []),
    ("b", f 1 ++ ["def print(n: Int):", "    pass"])] == .prints []

-- `List` is a name of the prelude too, in every file and through a star
-- import, until a file declares its own (`reach_local_type`, `star_prelude`,
-- `cyc_struct_list`).
#guard runFiles [("main", ["from a import g"] ++ main ["var xs = List[Int]()", "xs.append(1)", "print(g(xs))"]),
    ("a", ["def g(p: List[Int]) -> Int:", "    var n = List[Int]()", "    return len(p) + len(n)"])] == .prints ["1"]
#guard runFiles [("main", ["from a import *"] ++ main ["print(len([1]))"]),
    ("a", ["def len(x: List[Int]) -> Int:", "    return 7"])] == .prints ["7"]
#guard runFiles [("main", ["from a import g"] ++ main ["print(g(), len(List[Int]()))"]),
    ("a", ["@fieldwise_init", "struct List:", "    var n: Int", "def g() -> Int:", "    return List(4).n"])] ==
  .prints ["4 0"]

-- A name that a star import brings from the library and the model lacks is not unknown.
#guard runFiles [("main", ["from std.os import *"] ++ main ["print(getuid())"])] == .linkError .outside "main.mojo" 3

-- What a name imported by the main file says of itself is checked at the
-- import, before the bodies that follow it, and its body after them
-- (`imported_turn_*`).
private def wrongType : List String := main ["var s: Int = \"a\""]
#guard runFiles [("main", "from a import g" :: wrongType), ("a", ["def g(x: Zz) -> Int:", "    return 1"])] ==
  .rejected "unknownVariable"
#guard runFiles [("main", "from a import g" :: wrongType), ("a", ["def g(x: Int) -> Int:", "    return zz"])] ==
  .rejected "typeMismatch"
#guard runFiles [("main", "from a import S" :: wrongType), ("a", ["struct S(Zz):", "    var n: Int"])] ==
  .rejected "unknownVariable"
#guard runFiles [("main", "from a import N" :: main ["print(zz)"]), ("a", ["comptime N: Int = \"a\""])] ==
  .rejected "typeMismatch"

-- A wrong `from` import in a `comptime if` is no error until its name is
-- used, and a wrong `import` is (`imported_comptime_*`).
#guard runFiles [("main", main ["comptime if True:", "    from nope import f", "print(1)"])] == .prints ["1"]
#guard runFiles [("main", main ["comptime if False:", "    import nope", "print(1)"])] ==
  .linkError .invalidImport "main.mojo" 3

-- An unused constant of an imported function is not checked, and what a
-- constant calls is reached only through a use of it (`imported_const_*`).
#guard runFiles [("main", "from a import g" :: main ["g()"]),
    ("a", ["def g():", "    comptime N = zz", "    print(1)"])] == .prints ["1"]
private def noValue : List String := ["def g() -> Int:", "    var x: Int", "    return x", "comptime N = g()"]
#guard runFiles [("main", "from a import N" :: main ["print(1)"]), ("a", noValue)] == .prints ["1"]
#guard runFiles [("main", "from a import N" :: main ["comptime K = N", "print(1)"]), ("a", noValue)] ==
  .rejected "uninitializedUse"

-- A branch that a `comptime if` does not choose reaches what it calls, and
-- one that an `if` never takes does not (`reach_comptime_if`, `reach_const_if`).
#guard runFiles [("main", "from a import g" :: main ["comptime if False:", "    print(g())"]), ("a", noValue)] ==
  .rejected "uninitializedUse"
#guard runFiles [("main", "from a import g, M" :: main ["if M == 1:", "    print(g())"]),
    ("a", noValue ++ ["comptime M = 2"])] == .prints []

-- An import in a function hides the file's name until the function ends
-- (`local_shadow`).
#guard runFiles [("main", ["from a import f"] ++ main ["print(f())", "from b import f", "print(f())"]),
    ("a", f 1), ("b", f 2)] == .prints ["1", "2"]

-- Files may import each other, the main file included (`cyc_fn`, `cyc_main`).
#guard runFiles [("main", ["from a import g", "def h() -> Int:", "    return 7"] ++ main ["print(g())"]),
    ("a", ["from main import h", "def g() -> Int:", "    return h() + 1"])] == .prints ["8"]

-- Relative names (`rel_sibling`, `rel_parent`, `rel_main`).
#guard runFiles [("main", ["from p.m import g"] ++ main ["print(g())"]), ("p/__init__", []),
    ("p/m", ["from .n import f", "def g() -> Int:", "    return f()"]), ("p/n", f 4)] == .prints ["4"]
#guard runFiles [("main", ["from .a import f"] ++ main ["print(f())"]), ("a", f 1)] ==
  .linkError .invalidImport "main.mojo" 1

-- What cannot be found, at the file and line of its import or its use
-- (`missing_mod`, `missing_name`, `missing_attr`, `pkg_only`, `two_from`, `loc_def`).
#guard runFiles [("main", ["from a import f"] ++ main ["print(1)"])] == .linkError .invalidImport "main.mojo" 1
#guard runFiles [("main", ["from a import g"] ++ main ["print(1)"]), ("a", f 1)] ==
  .linkError .invalidImport "main.mojo" 1
#guard runFiles [("main", ["import a"] ++ main ["print(1)", "print(a.g())"]), ("a", f 1)] ==
  .linkError .invalidImport "main.mojo" 4
#guard runFiles [("main", ["import p"] ++ main ["print(p.m.f())"]), ("p/__init__", []), ("p/m", f 1)] ==
  .linkError .invalidImport "main.mojo" 3
#guard runFiles [("main", ["from a import f", "from b import f"] ++ main ["print(1)"]), ("a", f 1), ("b", f 1)] ==
  .linkError .invalidImport "main.mojo" 2
#guard runFiles [("main", ["from a import f"] ++ f 2 ++ main ["print(1)"]), ("a", f 1)] ==
  .linkError .duplicate "main.mojo" 2

-- An error in a declaration that nothing needs is not reported, a syntax
-- error included, nor one in an unused method (`lazy_syntax_body`,
-- `lazy_struct_method`); to name it in the main file is to need it
-- (`lazy_named_unused_body`).
#guard runFiles [("main", ["from a import f"] ++ main ["print(f())"]),
    ("a", f 1 ++ ["def g():", "    print(nope)", "def h(:", "    )"])] == .prints ["1"]
#guard runFiles [("main", ["from a import S"] ++ main ["print(S().k())"]),
    ("a", ["struct S:", "    def __init__(out self):", "        pass", "    def k(self) -> Int:", "        return 2",
      "    def m(self):", "        print(nope)"])] == .prints ["2"]
#guard runFiles [("main", ["from a import g"] ++ main ["print(1)"]), ("a", ["def g():", "    print(nope)"])] ==
  .rejected "unknownVariable"

-- The errors that need the paths of a body, only in what the main file
-- reaches (`flow_noret_named`, `turns_flow_dead_branch`).
#guard runFiles [("main", ["from a import g"] ++ main ["print(1)"]),
    ("a", ["def g() -> Int:", "    var x: Int", "    return x"])] == .prints ["1"]
#guard runFiles [("main", ["from a import g"] ++ main ["if False:", "    print(g())"]),
    ("a", ["def g() -> Int:", "    var x: Int", "    return x"])] == .prints []
#guard runFiles [("main", ["from a import g"] ++ main ["print(g())"]),
    ("a", ["def g() -> Int:", "    var x: Int", "    return x"])] == .rejected "uninitializedUse"

-- The mark of the joined names grows until no file has it before a digit.
#guard freshMark ["a__b"] == "__"
#guard freshMark ["x__1", "y"] == "___"
#guard writtenName "__" "Pair__1[S__12, Int]" == "Pair[S, Int]"
#guard writtenName "__" "foo___1" == "foo_"
#guard writtenName "" "foo__1" == "foo__1"
#guard runFiles [("main", ["from a import f__1"] ++ main ["print(f__1())"]),
    ("a", ["def f__1() -> Int:", "    return 9"])] == .prints ["9"]

-- Which files a program may read: every package on the way to a module.
#guard importedPaths ⟨[], ["main"]⟩ ["main"] "import a.b\nfrom p import m, n as k" ==
  [[], ["a"], ["a", "b"], [], ["p"], ["p", "m"], ["p", "n"]]
#guard importedPaths ⟨[], ["main"]⟩ ["p", "q", "m"] "from ..r import x" == [["p"], ["p", "r"], ["p", "r", "x"]]

-- A file is a program by itself when it imports only what the model has of
-- the library.
#guard !importsFiles "from std.hash import Hasher\ndef main():\n    pass"
#guard importsFiles "from std.hash import Hasher as H\ndef main():\n    pass"
#guard importsFiles "def main():\n    import a"

-- What the packages of the library have (`lib_has_*`, `lib_lacks_*`).
#guard libraryHas ["std", "math"] "sqrt" == some true
#guard libraryHas ["std", "math"] "nope" == some false
#guard libraryHas ["std", "math", "math"] "sqrt" == none
#guard isLibraryModule ["std", "bit"] && !isLibraryModule ["std", "nope"]
#guard runFiles [("main", ["from std.bit import pop_count"] ++ main ["print(1)"])] == .prints ["1"]
#guard runFiles [("main", ["from std.bit import nope"] ++ main ["print(1)"])] == .linkError .invalidImport "main.mojo" 1
#guard runFiles [("main", ["from std.nope import x"] ++ main ["print(1)"])] == .linkError .invalidImport "main.mojo" 1
#guard runFiles [("main", ["import std.math"] ++ main ["print(1)", "_ = std.math.nope"])] ==
  .linkError .invalidImport "main.mojo" 4

/-- The files of a program that imports `first` and then `second`. -/
private def twoImports (first second : String) (body : List String) : List (String × List String) :=
  [("main", [first, second] ++ main body), ("a", f 1), ("p/__init__", []), ("p/m", f 2), ("p/n", f 3),
    ("q", ["import p.m as m"])]

-- A module found inside a package takes the name from an imported function,
-- and not from another such module; no other two may share it (`taken_*`).
#guard runFiles (twoImports "from a import f" "from p import m as f" ["print(f.f())"]) == .prints ["2"]
#guard runFiles (twoImports "from p import m as f" "from p import n as f" ["print(f.f())"]) == .prints ["2"]
#guard runFiles (twoImports "from q import m as f" "from p import n as f" ["print(f.f())"]) == .prints ["3"]
#guard runFiles (twoImports "from p import m as f" "from a import f" ["print(1)"]) ==
  .linkError .invalidImport "main.mojo" 2
#guard runFiles (twoImports "from a import f" "from q import m as f" ["print(1)"]) ==
  .linkError .invalidImport "main.mojo" 2

-- A syntax error in another file comes after those of the main file, where the
-- declaration that has it is needed (`random_syntax_*`).
#guard runFiles [("main", ["from a import f"] ++ main ["f(1)", "print(nosuch)"]), ("a", ["def f(x: Int):", "    print(1 +)"])] ==
  .rejected "unknownVariable"
#guard runFiles [("main", ["from a import f"] ++ main ["f(1)"]), ("a", ["def f(x: Int):", "    print(nosuch)", "    print(1 +)"])] ==
  .rejected "unknownVariable"
#guard runFiles [("main", ["from a import f"] ++ main ["f(1)"]), ("a", ["def f(x: Int):", "    print(1 +)", "    print(nosuch)"])] ==
  .syntaxError "a.mojo" 2
#guard runFiles [("main", ["from a import f"] ++ main ["print(1 +)"]), ("a", ["def f(x: Nope):", "    pass"])] ==
  .rejected "unknownVariable"
#guard runFiles [("main", ["from a import f", "struct S:", "    def m(self):", "        print(1 +)"] ++ main ["f(1)"]),
    ("a", ["def f(x: Int):", "    print(nosuch)"])] == .syntaxError "main.mojo" 4
#guard runFiles [("main", ["from a import f"] ++ main ["f(1)"]), ("a", ["def f(x: Int):", "    pass", "def g():", "    print(1 +)"])] ==
  .prints []

end MojoGrimoireTest.Driver.Files
