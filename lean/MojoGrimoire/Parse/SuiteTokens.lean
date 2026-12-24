import MojoGrimoire.Core.HelperNames
import MojoGrimoire.Parse.Brackets
import MojoGrimoire.Parse.BenchmarkSource
import MojoGrimoire.Parse.TestingSource

/-!
The uses of `TestSuite` that name functions in brackets (#2053), rewritten to
calls of the text of the library.

A suite needs the name of each test besides the function, and only the text
of the program has it. So `suite.test[f]()` gives the name as an argument,
`suite.test[f]("f")`, and so does `suite.skip[f]()`.
`TestSuite.discover_tests[…](…)` calls a method made for these brackets, whose
name in the parsed program holds them, so that the program prints as it was
written. The method registers each test that they name: the functions of the
file for `__functions_in_module()`, those of a tuple `(f, g)`, or those that a
`comptime` constant of the file holds.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- The first line `comptime x = …` among the tokens `toks`: the tokens of
its value. -/
def constantTokens (x : Name) : List Token → Option (List Tok)
  | ⟨.ident "comptime", _⟩ :: ⟨.ident y, l⟩ :: ⟨.sym "=", l'⟩ :: ts =>
    if x == y then some ((ts.takeWhile (·.tok != .newline)).map (·.tok))
    else constantTokens x (⟨.ident y, l⟩ :: ⟨.sym "=", l'⟩ :: ts)
  | _ :: ts => constantTokens x ts
  | [] => none

/-- The names of the tuple of functions `(f, g)`, from its `(`. -/
def tupleNames : List Tok → Option (List Name)
  | [.sym "(", .sym ")"] => some []
  | [.sym "(", .ident x, .sym ",", .sym ")"] => some [x]
  | .sym "(" :: ts => go ts
  | _ => none
where
  /-- Reads the names up to the `)`. -/
  go : List Tok → Option (List Name)
    | [.ident x, .sym ")"] | [.ident x, .sym ",", .sym ")"] => some [x]
    | .ident x :: .sym "," :: ts => (go ts).map (x :: ·)
    | _ => none

/-- The functions that brackets of `discover_tests` name. -/
inductive Discovered where
  /-- Every function of the file but `main`. -/
  | everyOne
  /-- Those of a tuple. -/
  | those (names : List Name)
  deriving BEq

/-- The functions that the tokens `inner`, between the brackets of a call of
`discover_tests` in the file `toks`, name. -/
def discovered (toks : List Token) (inner : List Tok) : Option Discovered :=
  let direct (ts : List Tok) : Option Discovered :=
    if ts == [.ident "__functions_in_module", .sym "(", .sym ")"] then some .everyOne
    else (tupleNames ts).map .those
  match inner with
  | [.ident x] => constantTokens x toks >>= direct
  | ts => direct ts

/-- The brackets of each call of `discover_tests` among the tokens. -/
def discoveries : List Token → List (List Tok)
  | [] => []
  | t :: ts =>
    match t.tok, closedBrackets 0 ts with
    | .ident "discover_tests", some (inner, _) => (inner.drop 1).dropLast :: discoveries ts
    | _, _ => discoveries ts

/-- The name that `discover_tests` with brackets for the functions `which` has
in a parsed program: the text of both. -/
def discoverText (which : Discovered) : Name :=
  "discover_tests[" ++ (match which with
    | .everyOne => "__functions_in_module()"
    | .those [x] => s!"({x},)"
    | .those xs => "(" ++ ", ".intercalate xs ++ ")") ++ "]"

/-- The name of the method of the text of the library for the `k`th of these
names, which has arguments when `withArgs` holds. -/
def discoverName (k : Nat) (withArgs : Bool) : Name := s!"_discover{k}" ++ if withArgs then "_given" else ""

/-- The name that a report has for the function that the tokens `inner`
between brackets name: `f` for `S.f` and for `f[3]`. -/
def testName : List Tok → Option Name
  | [.ident x] | .ident x :: .sym "[" :: _ => some x
  | .ident _ :: .sym "." :: ts => testName ts
  | _ => none

/-- The function at the top level of the file that each line belongs to, for
the first token of each `def` there: its line and its name, last first. -/
def topFunctions (toks : List Token) : List (Nat × Name) :=
  let step (acc : Nat × Bool × List (Nat × Name)) (t : Token) : Nat × Bool × List (Nat × Name) :=
    match acc, t.tok with
    | (depth, _, out), .indent _ => (depth + 1, false, out)
    | (depth, _, out), .dedent => (depth - 1, false, out)
    | (0, _, out), .ident "def" => (0, true, out)
    | (depth, true, out), .ident x => (depth, false, (t.line, x) :: out)
    | (depth, _, out), _ => (depth, false, out)
  (toks.foldl step (0, false, [])).2.2

/-- Whether the line `line` of the file `toks` belongs to its `main`. -/
def inMain (toks : List Token) (line : Nat) : Bool :=
  ((topFunctions toks).find? (·.1 ≤ line)).any (·.2 == "main")

/-- The tokens `toks` of a file, which imports `TestSuite`, with the calls
above rewritten, with `TestSuite._given(…)` for `TestSuite(…)` with arguments,
and with `TestResult(1)` for `TestResult.pass`, a member that is no name.
`fuel` bounds the number of tokens. -/
def rewriteSuites (all : List Token) : Nat → List Token → Except SyntaxError (List Token)
  | 0, toks => pure toks
  | _, [] => pure []
  | fuel + 1, dot@⟨.sym ".", _⟩ :: f@⟨.ident m, line⟩ :: open_@⟨.sym "[", _⟩ :: ts => do
    let again := rewriteSuites all fuel
    let some (inner, after) := closedBrackets 0 (open_ :: ts) | return dot :: (← again (f :: open_ :: ts))
    let named := (inner.drop 1).dropLast
    if m == "discover_tests" then
      let some which := discovered all named |
        throw ⟨line, "outside the subset: `discover_tests` of other functions"⟩
      -- The function would be one of its own tests, which the compiler gives up on.
      if which == .everyOne && !inMain all line then
        throw ⟨line, "outside the subset: `discover_tests` of every function outside `main`"⟩
      return dot :: ⟨.ident (discoverText which), line⟩ :: (← again after)
    if m == "test" || m == "skip" then
      if let ⟨.sym "(", l⟩ :: ⟨.sym ")", l'⟩ :: rest := after then
        let some x := testName named | throw ⟨line, "outside the subset: a test that is not a name"⟩
        return dot :: f :: inner.map (⟨·, line⟩) ++ ⟨.sym "(", l⟩ :: ⟨.str x, line⟩ :: ⟨.sym ")", l'⟩ :: (← again rest)
    return dot :: (← again (f :: open_ :: ts))
  | fuel + 1, s@⟨.ident "TestSuite", line⟩ :: open_@⟨.sym "(", _⟩ :: x@⟨.ident _, _⟩ :: ts => do
    return s :: ⟨.sym ".", line⟩ :: ⟨.ident "_given", line⟩ :: open_ :: x :: (← rewriteSuites all fuel ts)
  | fuel + 1, r@⟨.ident "TestResult", line⟩ :: dot@⟨.sym ".", _⟩ :: m@⟨.ident x, _⟩ :: ts => do
    let again := rewriteSuites all fuel
    match ["skip", "pass", "fail"].idxOf? x with
    | some n => return r :: ⟨.sym "(", line⟩ :: ⟨.int n, line⟩ :: ⟨.sym ")", line⟩ :: (← again ts)
    | none => return r :: (← again (dot :: m :: ts))
  | fuel + 1, t :: ts => return t :: (← rewriteSuites all fuel ts)

/-- The tokens `toks` without each line `comptime x = …` that gives a name to
functions (`discovered`), which a call of `discover_tests` has read. Such a
value has no other use in the subset. -/
def withoutTestLists (all : List Token) : Nat → List Token → Except SyntaxError (List Token)
  | 0, toks => pure toks
  | _, [] => pure []
  | fuel + 1, c@⟨.ident "comptime", line⟩ :: x@⟨.ident y, _⟩ :: e@⟨.sym "=", _⟩ :: ts => do
    let value := (ts.takeWhile (·.tok != .newline)).map (·.tok)
    let functions := (discoveries all).contains [.ident y] || value.contains (.ident "__functions_in_module")
    if !functions || (discovered [] value).isNone then return c :: (← withoutTestLists all fuel (x :: e :: ts))
    if (all.filter (·.tok == .ident y)).length != 1 + ((discoveries all).filter (· == [.ident y])).length then
      throw ⟨line, "outside the subset: a tuple of functions as a value"⟩
    withoutTestLists all fuel ((ts.dropWhile (·.tok != .newline)).drop 1)
  | fuel + 1, t :: ts => return t :: (← withoutTestLists all fuel ts)

/-- The tokens `toks` of a program with the names `imports`, with its uses of
`TestSuite` rewritten (`rewriteSuites`). -/
def suiteTokens (imports : List Name) (toks : List Token) : Except SyntaxError (List Token) := do
  unless imports.contains "TestSuite" || imports.contains "TestResult" do return toks
  withoutTestLists toks toks.length (← rewriteSuites toks toks.length toks)

/-- Whether the function `fd` of `prog` is a test that a suite can hold: it
has no parameters and no result, may raise, and is the only one of its
name. -/
def isTest (prog : Program) (fd : FunDecl) : Bool :=
  fd.params.isEmpty && fd.result == .noneType && fd.raises &&
    (prog.funs.filter (·.name == fd.name)).length == 1 &&
    (prog.generics.lookup fd.name).isNone && (prog.signatures.lookup fd.name).isNone

/-- The methods for the `k`th `discover_tests` that the program `prog` calls
(`discoverName`), on the functions `which`. They register those whose names
start with `test_`, or raise the error for the first that is no test. -/
def discoverSource (prog : Program) (which : Discovered) (k : Nat) : String :=
  let own := prog.funs.filter fun fd => !ofOtherFile prog.mark fd.name && fd.name != "main"
  let found := match which with
    | .everyOne => own
    | .those xs => xs.filterMap fun x => prog.funs.find? (·.name == x)
  let tests := found.filter (·.name.startsWith "test_")
  let body (start : String) := match tests.find? (!isTest prog ·) with
    | some fd =>
      s!"        raise Error(\"test function '{writtenName prog.mark fd.name}' has nonconforming signature\")\n"
    | none =>
      let one (fd : FunDecl) := s!"        suite.test[{fd.name}](\"{writtenName prog.mark fd.name}\")\n"
      s!"        var suite = {start}\n" ++ String.join (tests.map one) ++ "        return suite^\n"
  let method (withArgs : Bool) (params start : String) := s!"
    @staticmethod
    def {discoverName k withArgs}({params}) raises -> Self:
{body start}"
  method false "" "Self()" ++ method true "*, var cli_args: List[StaticString]" "Self._given(cli_args=cli_args^)"

/-- The functions that the calls of `discover_tests` in the file `toks` name,
each list once. -/
def discoveredLists (toks : List Token) : List Discovered :=
  ((discoveries toks).filterMap (discovered toks)).eraseDups

/-- The expression `e` of a file, whose tokens are `toks`, with a call of
`discover_tests` as one of the method that the library has for it
(`discoverSource`). -/
def bindDiscovery (toks : List Token) (e : Expr) : Expr :=
  match e with
  | .method p m args =>
    match (discoveredLists toks).findIdx? (discoverText · == m) with
    | some k => .method p (discoverName k (!args.isEmpty)) args
    | none => e
  | e => e

/-- The text of the helpers that the program `prog`, whose tokens are `toks`,
imports. The types that a suite uses come with it. -/
def helperSources (toks : List Token) (prog : Program) : List String :=
  let asked := prog.imported.filter helperNames.contains
  let suite := asked.contains "TestSuite"
  let parts := if asked.any (suiteParts.contains ·) || suite then [testResultSource, testReportSource, suiteReportSource] else []
  let more := (discoveredLists toks).zipIdx.map fun (which, k) => discoverSource prog which k
  let sources := parts ++ (if suite then [suiteSource (String.join more)] else []) ++
    ((asked.filter fun x => x != "TestSuite" && !suiteParts.contains x && !benchmarkNames.contains x).map fun x =>
      if x == "assert_raises" then assertRaisesSource else heldBackSource x) ++ benchmarkSources asked
  -- A type that the program declares itself hides the one of the library.
  suiteParts.foldl (init := sources) fun texts x =>
    if prog.structs.any (·.name == x) then texts.map (·.replace x ("_" ++ x)) else texts

end MojoGrimoire.Parse
