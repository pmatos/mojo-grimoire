import MojoGrimoire.Core.HelperNames
import MojoGrimoire.Parse.ModuleNames

/-!
Which file sees the methods that the library gives its types by extensions
(#2508): `strategy` of vectors, lists, texts and code points, which modules of
`std.testing.prop.strategy` declare.

A file has the extensions of a module that it imports with a star at once, and
those of the module of a name `x` that it imports once `x` is resolved. The main
file resolves the names of an import where the import stands. Any other file
resolves a name when something needs it: a statement that is read before, or the
signature of a declaration that is used. A file passes on what it has by then.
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

/-- The extensions that the module of the library at `path` has, each by the type
of what its methods make (`strategyTypes`). -/
def moduleExtensions (path : List Name) : List Name :=
  match showPath path with
  | "std.testing.prop.strategy" => strategyTypes
  | "std.testing.prop.strategy.simd_strategy" => ["_SIMDStrategy"]
  | "std.testing.prop.strategy.list_strategy" => ["_ListStrategy"]
  | "std.testing.prop.strategy.string_strategy" => ["_StringStrategy"]
  | _ => []

/-- The extensions of the module that declares the name `x` of `std.testing.prop`. -/
def declaringExtensions (x : Name) : List Name :=
  if x == "Strategy" then strategyTypes else if strategyTypes.contains x then [x] else
    if x == "_CodepointStrategy" then ["_StringStrategy"] else []

/-- What the renaming knows of the extensions that the files have: whether the
program can have any; those that each file has from names; the names that a file
has resolved, by its number; those of an import in a function, by the file, the
line and the name; and whether a call sees one. -/
structure ShownExtensions where
  active : Bool := false
  files : List (Nat × Name) := []
  resolved : List (Nat × Name) := []
  inner : List ((Nat × Nat × Name) × List Name) := []
  used : Bool := false

/-- The state where the file number `k` has the extensions `es` too. -/
def ShownExtensions.give (s : ShownExtensions) (k : Nat) (es : List Name) : ShownExtensions :=
  { s with files := (es.map (k, ·)).filter (!s.files.contains ·) ++ s.files }

/-- The value of a lookup, or `other` when it stops. The renaming reports its
error. -/
def linkOr {α : Type} (other : α) (l : Link α) : Link α := do
  try l catch _ => pure other

/-- The extensions that the star imports of the file `r` give it, by those of the
files that they name too. `seen` holds the files on the way. -/
def starExtensions : Nat → List Nat → ReadModule → Link (List Name)
  | 0, _, _ => pure []
  | n + 1, seen, r => do
    if seen.contains r.number then return []
    let mut out := []
    for i in r.items do
      if let .imports (.star m) := i.form then
        out := out ++ (← linkOr [] do
          let found ← locate linkFuel r.found.file i.line m
          if found.path.head? == some "std" then pure (moduleExtensions found.path)
          else starExtensions n (r.number :: seen) (← readModule linkFuel found))
    return out

/-- The extensions that the file `r` has. -/
def fileExtensions (s : ShownExtensions) (r : ReadModule) : Link (List Name) :=
  return (s.files.filter (·.1 == r.number)).map (·.2) ++ (← starExtensions 100 [] r)

/-- The names in the header of the declaration `i`: in the signature of a
function, the traits and the parameters of a type, or a constant and its value. -/
def headerWords (i : Item) : List Name :=
  let toks := afterDecorators i.tokens.length i.tokens
  let head := match i.form with
    | .declares .constant _ => toks
    | _ => toks.takeWhile fun t => !(t.tok matches .newline | .indent _)
  (head.zip (.newline :: head.map (·.tok))).filterMap fun (t, before) => match t.tok with
    | .ident x => if before == .sym "." then none else some x
    | _ => none

mutual
/-- What the name `x` that the file `r` takes from the module `m` at the line
`line` gives it. -/
def givenExtensions : Nat → ShownExtensions → ReadModule → Nat → ModulePath → Name → Link (ShownExtensions × List Name)
  | 0, s, _, _, _, _ => pure (s, [])
  | n + 1, s, r, line, m, x => linkOr (s, []) do
    let found ← locate linkFuel r.found.file line m
    if found.path.head? == some "std" then return (s, moduleExtensions found.path ++ declaringExtensions x)
    let r' ← readModule linkFuel found
    let s ← resolveShown n s r' x
    return (s, ← fileExtensions s r')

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
          for w in headerWords i do s ← resolveShown n s r w
      | .imports (.names m ns) =>
        for (y, k) in ns do
          if k.getD y == x then
            bound := true
            let (s', es) ← givenExtensions n s r i.line m y
            s := s'.give r.number es
      | .imports (.modules ms) => if ms.any fun (m, k) => k.getD (m.parts.headD "") == x then bound := true
      | .imports (.star _) => pure ()
    if bound then return s
    for i in r.items.reverse do
      if let .imports (.star m) := i.form then
        let has ← linkOr false do
          return (← lookupName linkFuel (← locate linkFuel r.found.file i.line m) x true []).isSome
        if has then
          let (s', es) ← givenExtensions n s r i.line m x
          return s'.give r.number es
    return s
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
