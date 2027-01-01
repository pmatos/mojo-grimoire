import MojoGrimoire.Core.HelperNames
import MojoGrimoire.Parse.ModuleNames

/-!
Which file sees the methods that the library gives its types by extensions
(#2508): `strategy` of vectors, lists, texts and code points, which modules of
`std.testing.prop.strategy` declare.

A file has at any time what a module has that it imports with a star, and it gets
what the module of a name `x` that it imports has once `x` is resolved. The main
file resolves the names of an import where the import stands, and those of an
import in a function after all its bodies, unless something needs them before. Any other file
resolves a name when something needs it: a statement that is read before, or the
signature of a declaration that is used. A file passes on what it has by then. So
does a module of the library: `std.testing.prop` has none of the extensions until a
file takes `Strategy` from it, and all of them from then on.
The rule is in `tests/sweep/property-tests-names/README.md`.

The renaming of a program (`MojoGrimoire.Parse.ModuleScopes`) goes through its
names in this order. It writes what a call sees into the name of the method
(`seenMethod`), since only later phases know the type that has it.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- The methods that extensions of `std.testing.prop.strategy` declare. -/
def strategyMethods : List Name := ["strategy", "ascii_strategy", "utf8_strategy"]

/-- The members that the trait `Strategy` asks for. -/
def strategyMembers : List Name := ["Value", "value"]

/-- The extensions that the module `module` of the library has from the start, each by the type
of what its methods make (`strategyTypes`). -/
def moduleExtensions (module : String) : List Name :=
  match module with
  | "std.testing.prop.strategy" => strategyTypes
  | "std.testing.prop.strategy.simd_strategy" => ["_SIMDStrategy"]
  | "std.testing.prop.strategy.list_strategy" => ["_ListStrategy"]
  | "std.testing.prop.strategy.string_strategy" => ["_StringStrategy"]
  | _ => []

/-- The module that declares the name `x` of `std.testing.prop`. -/
def declaringModule (x : Name) : String :=
  let strategies := "std.testing.prop.strategy"
  match x with
  | "Strategy" => strategies
  | "_SIMDStrategy" => strategies ++ ".simd_strategy"
  | "_ListStrategy" => strategies ++ ".list_strategy"
  | "_StringStrategy" | "_CodepointStrategy" => strategies ++ ".string_strategy"
  | "PropTest" | "PropTestConfig" | "_PropTestError" => "std.testing.prop.runner"
  | _ => ""

/-- What the renaming knows of the extensions that the files have: whether the
program can have any; those that each file has from names; the names that a file
has resolved, by its number; those of an import in a function, by the file, the
line and the name; the names that the imports in functions of the main file take, by the
line and the name there, last first; the modules of the library that have got all; and whether a call sees one. -/
structure ShownExtensions where
  active : Bool := false
  files : List (Nat × Name) := []
  resolved : List (Nat × Name) := []
  inner : List ((Nat × Nat × Name) × List Name) := []
  waiting : List (Nat × Name × ModulePath × Name) := []
  library : List Name := []
  used : Bool := false

/-- The state where the file number `k` has the extensions `es` too. -/
def ShownExtensions.give (s : ShownExtensions) (k : Nat) (es : List Name) : ShownExtensions :=
  { s with files := (es.map (k, ·)).filter (!s.files.contains ·) ++ s.files }

/-- The value of a lookup, or `other` when it stops. The renaming reports its
error. -/
def linkOr {α : Type} (other : α) (l : Link α) : Link α := do
  try l catch _ => pure other

/-- The extensions that the module `module` of the library has by now. -/
def ShownExtensions.ofLibrary (s : ShownExtensions) (module : String) : List Name :=
  if s.library.contains module then strategyTypes else moduleExtensions module

/-- The state after something takes the name `x` from the module of the library at `path`, which
has all the extensions once that is `Strategy`. -/
def ShownExtensions.take (s : ShownExtensions) (path : List Name) (x : Name) : ShownExtensions :=
  if x == "Strategy" then { s with library := showPath path :: s.library } else s

/-- The extensions that the file `r` has by now: those that names gave it, and those of
the modules that it imports with a star. -/
def fileExtensions (s : ShownExtensions) (r : ReadModule) : Link (List Name) :=
  go 100 [] r
where
  /-- Those of the file `r`, where `seen` holds the files on the way. -/
  go : Nat → List Nat → ReadModule → Link (List Name)
    | 0, _, _ => pure []
    | n + 1, seen, r => do
      if seen.contains r.number then return []
      let mut out := (s.files.filter (·.1 == r.number)).map (·.2)
      for i in r.items do
        if let .imports (.star m) := i.form then
          out := out ++ (← linkOr [] do
            let found ← locate linkFuel r.found.file i.line m
            if found.path.head? == some "std" then pure (s.ofLibrary (showPath found.path))
            else go n (r.number :: seen) (← readModule linkFuel found))
      return out

/-- The names in the header of the declaration `i`, each with those after its dots: in the
signature of a function, the traits and the parameters of a type, or a constant and its value. -/
def headerPaths (i : Item) : List (List Name) :=
  let toks := afterDecorators i.tokens.length i.tokens
  let head := match i.form with
    | .declares .constant _ => toks
    | _ => toks.takeWhile fun t => !(t.tok matches .newline | .indent _)
  go head.length none (head.map (·.tok))
where
  /-- Those in the rest of the tokens, where `path` is the one before them. -/
  go : Nat → Option (List Name) → List Tok → List (List Name)
    | n + 1, some path, .sym "." :: .ident x :: ts => go n (some (path ++ [x])) ts
    | n + 1, path, t :: ts =>
      let next := match t with
        | .ident x => some [x]
        | _ => none
      path.toList ++ go n next ts
    | _, path, _ => path.toList

mutual
/-- What the name `x` that the file `r` takes from the module `m` at the line
`line` gives it. -/
def givenExtensions : Nat → ShownExtensions → ReadModule → Nat → ModulePath → Name → Link (ShownExtensions × List Name)
  | 0, s, _, _, _, _ => pure (s, [])
  | n + 1, s, r, line, m, x => linkOr (s, []) do
    let found ← locate linkFuel r.found.file line m
    if found.path.head? == some "std" then
      let s := s.take found.path x
      return (s, s.ofLibrary (showPath found.path) ++ s.ofLibrary (declaringModule x))
    let r' ← readModule linkFuel found
    let s ← resolveShown n s r' x
    return (s, ← fileExtensions s r')

/-- What the name `x` gives to the file `r` that has it from the star import of the module
`m` at the line `line`, if it has. An import that leads there counts for `r` and not for
the file of the import. -/
def starredExtensions :
    Nat → ShownExtensions → ReadModule → Nat → ModulePath → Name → Link (Option (ShownExtensions × List Name))
  | 0, _, _, _, _, _ => pure none
  | n + 1, s, r, line, m, x => linkOr none do
    let found ← locate linkFuel r.found.file line m
    if (← lookupName linkFuel found x true []).isNone then return none
    if found.path.head? == some "std" then return some (s, s.ofLibrary (declaringModule x))
    let r' ← readModule linkFuel found
    for i in r'.items do
      match i.form with
      | .declares _ y => if y == x then return some (← resolveShown n s r' x, [])
      | .imports (.names m ns) =>
        for (y, k) in ns do
          if k.getD y == x then return some (← givenExtensions n s r' i.line m y)
      | _ => pure ()
    for i in r'.items.reverse do
      if let .imports (.star m) := i.form then
        if let some got ← starredExtensions n s r' i.line m x then return some got
    return some (s, [])

/-- The state after the file `r` resolves the name `x`, which it declares or
imports. Only the first time gives it something. -/
def resolveShown : Nat → ShownExtensions → ReadModule → Name → Link ShownExtensions
  | 0, s, _, _ => pure s
  | n + 1, s, r, x => do
    if s.resolved.contains (r.number, x) then return s
    let mut s := { s with resolved := (r.number, x) :: s.resolved }
    let mut bound := false
    for i in r.items do
      match i.form with
      | .declares _ y =>
        if y == x then
          bound := true
          for p in headerPaths i do s ← resolvePath n s r p
      | .imports (.names m ns) =>
        for (y, k) in ns do
          if k.getD y == x then
            bound := true
            let (s', es) ← givenExtensions n s r i.line m y
            s := s'.give r.number es
      | .imports (.modules ms) => if ms.any fun (m, k) => k.getD (m.parts.headD "") == x then bound := true
      | .imports (.star _) | .extends _ => pure ()
    if bound then return s
    for i in r.items.reverse do
      if let .imports (.star m) := i.form then
        if let some (s', es) ← starredExtensions n s r i.line m x then return s'.give r.number es
    return s

/-- The state after something takes the name `x` from the module at `path`, as `a.b.x` does.
Only that module gets something. -/
def resolveMember : Nat → ShownExtensions → List Name → Name → Link ShownExtensions
  | 0, s, _, _ => pure s
  | n + 1, s, path, x => linkOr s do
    if path.head? == some "std" then return s.take path x
    let some found := (← read).find path | return s
    resolveShown n s (← readModule linkFuel found) x

/-- The state after the file `r` resolves the names `p`, each a member of what those before
it name. -/
def resolvePath : Nat → ShownExtensions → ReadModule → List Name → Link ShownExtensions
  | n + 1, s, r, x :: xs => do
    let mut s ← resolveShown n s r x
    if xs.isEmpty then return s
    if let some (.module path _) ← linkOr none (lookupName linkFuel r.found x false []) then
      let mut path := path
      for y in xs do
        s ← resolveMember n s path y
        path := path ++ [y]
    return s
  | _, s, _, _ => pure s
end

/-- The mark in the name of a method whose call sees some of the extensions of the
program and not all, which no program can write. -/
def seenMark : String := "$sees"

/-- The method `m` of a call that sees the extensions `es`. -/
def seenMethod (m : Name) (es : List Name) : Name :=
  if strategyTypes.all es.contains then m else m ++ seenMark ++ String.join (strategyTypes.filter es.contains)

/-- The method that a program writes for `m`, and the extensions that a call of it
sees, if it is one of `strategyMethods`. -/
def seenMethod? (m : Name) : Option (Name × List Name) :=
  match m.splitOn seenMark with
  | [x] => if strategyMethods.contains x then some (x, strategyTypes) else none
  | [x, es] => some (x, strategyTypes.filter fun e => (es.splitOn e).length > 1)
  | _ => none

/-- The method `m` as the program writes it. -/
def writtenMethod (m : Name) : Name := ((seenMethod? m).map (·.1)).getD m

/-- Whether the tokens `ts`, where the last one before them is `before`, start with the name
of a method that is called and that may be one of an extension. -/
def callsStrategy (before : Option Tok) (ts : List Token) : Bool :=
  match before, ts with
  | some (.sym "."), t :: after :: _ => after.tok == .sym "(" && match t.tok with
    | .ident x => (seenMethod? x).isSome
    | _ => false
  | _, _ => false

/-- Each call of such a method in the tokens `ts`, by its name there. -/
def strategyCalls (ts : List Token) : List Name :=
  go none ts
where
  /-- Those in the rest of the tokens, after `before`. -/
  go (before : Option Tok) : List Token → List Name
    | [] => []
    | t :: ts => match callsStrategy before (t :: ts), t.tok with
      | true, .ident x => x :: go (some t.tok) ts
      | _, _ => go (some t.tok) ts

/-- The tokens `ts` where the calls of such methods have the names `names` instead, in order. -/
def withStrategyCalls (names : List Name) (ts : List Token) : List Token :=
  go names none ts
where
  /-- The rest of the tokens, after `before`, with the names that are left. -/
  go (names : List Name) (before : Option Tok) : List Token → List Token
    | [] => []
    | t :: ts => match callsStrategy before (t :: ts), names with
      | true, x :: names => { t with tok := .ident x } :: go names (some t.tok) ts
      | _, _ => t :: go names (some t.tok) ts

/-- Whether the program of the texts `sources` may use an extension of `std.testing.prop`:
one calls a method of that name, and one names the package. -/
def namesStrategies (sources : List String) : Bool :=
  let names (word : String) := sources.any fun s => (s.splitOn word).length > 1
  if !(names "strategy" && names "testing") then false else
  let read := sources.map (lexAll · |>.tokens)
  read.any (fun ts => !(strategyCalls ts).isEmpty) && read.any (·.any (·.tok == .ident "testing"))

/-- The names that the condition of a conditional expression holds, which is
read before the value whose rest the tokens `ts` are. -/
def conditionWords (ts : List Token) : List Name :=
  let line := ts.takeWhile fun t => !(t.tok matches .newline)
  -- `depth` counts the brackets that open after the value, and `other` says that
  -- a comma has ended the argument or the element that holds it.
  let rec go (depth : Nat) (other : Bool) : List Token → List Token
    | [] => []
    | t :: ts => match t.tok with
      | .sym "(" | .sym "[" | .sym "{" => go (depth + 1) other ts
      | .sym ")" | .sym "]" | .sym "}" => if depth == 0 then go 0 false ts else go (depth - 1) other ts
      | .sym "," => go depth (other || depth == 0) ts
      | .ident "if" => if depth == 0 && !other then ts.takeWhile (·.tok != .ident "else") else go depth other ts
      | _ => go depth other ts
  (go 0 false line).filterMap fun t => match t.tok with
    | .ident x => some x
    | _ => none

end MojoGrimoire.Parse
