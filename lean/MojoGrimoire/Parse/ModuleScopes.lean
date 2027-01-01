import MojoGrimoire.Parse.ShownExtensions

/-!
The names inside a declaration, in a program of several files (#1817).

A program of several files is read as one text that holds the declarations
it needs, each under a name of its own: the declaration `f` of the file
number `k` becomes `f__k`. This module renames the uses. It works on the
tokens of a declaration, before they are parsed, so that whatever the
parser makes of a name afterwards refers to the right declaration.

A name inside a declaration is looked up from its use outward: in each block
around it, among the names declared before it, and then in its file
(`lookupName`). A parameter, a variable, the variable of a loop or a
handler, and a nested function hide the names of the file, and keep their
own. A path such as `a.b.f` through modules becomes the name of the
declaration it leads to. A bare name never refers to a member of a struct.

An import in a function counts from its place to the end of its block, and
hides the file's names. It may stand only in the body of a function or of a
`comptime if` or `for`.

An error of a name becomes a name that nothing declares, at the place of
the use, so that it is reported where a check of the program first meets it.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- What a name of a block is bound to: nothing that a file declares, as a
variable is; the same for a parameter in brackets; what the program calls by
the name `n` instead (`redeclaredName`); the module that a local `import` names; or
the name that a local `from` import takes from a module. -/
inductive LocalBinding where
  | hidden
  | parameter
  | own (n : Name)
  | module (m : ModulePath) (renamed : Bool) (line : Nat)
  | name (m : ModulePath) (n : Name) (line : Nat)

/-- A block: its names, last first; its star imports, last first; whether an
import may stand in it; whether it is the body of a struct or a trait, whose
names are members; whether it stands for the file itself, whose names have
their own lookup; whether the last compound statement in it was a
`comptime if`, which an `else` continues; and whether it is the body of a
`comptime if` or a `comptime for`. -/
structure Block where
  names : List (Name × LocalBinding) := []
  stars : List (ModulePath × Nat) := []
  imports : Bool := false
  type : Bool := false
  file : Bool := false
  comptimeIf : Bool := false
  compileTime : Bool := false

/-- What the renaming of a program gathers: the separator of the names it
makes; the declarations that something needs, last first; the names of the
library that the prelude lacks and something uses; the errors, each under
the name that stands for it; and those of the local imports of the main
file, which are reported after the bodies of its functions; the line at
which the logical line ends that is renamed; and what the files see of the
extensions of the library. -/
structure WalkState where
  mark : String
  needed : List (Nat × Name) := []
  library : List Name := []
  errors : Array LinkError := #[]
  late : List Nat := []
  lineEnd : Nat := 0
  shown : ShownExtensions := {}

/-- The monad of the renaming of one file. -/
abbrev Walk := ReaderT ReadModule (StateT WalkState Link)

/-- The name in the joined program of the declaration `n` of the file number
`k`: its own, the mark and the number, but for the `main` of the main
file. -/
def joinedName (mark : String) (k : Nat) (n : Name) : Name :=
  if k == 0 && n == "main" then n else n ++ mark ++ toString k

/-- The name in the joined program of a constant, a parameter in brackets or a
variable of a declaration that is named `n` like something else that the
declaration can see: a name of the prelude, or a parameter in brackets. -/
def redeclaredName (mark : String) (n : Name) : Name := n ++ mark ++ "00"

/-- The name that stands for the error number `i`. -/
def errorName (mark : String) (i : Nat) : Name := s!"unresolved{mark}0_{i}"

/-- The name that stands for a new error. -/
def reportName (e : LinkError) : Walk Name := do
  let s ← get
  match s.errors.findIdx? (· == e) with
  | some i => return errorName s.mark i
  | none =>
    set { s with errors := s.errors.push e }
    return errorName s.mark s.errors.size

/-- The result of a lookup, with its error as a value. -/
def attempt {α : Type} (l : Link α) : Walk (Except LinkError α) :=
  ((do try return .ok (← l) catch e => return .error e.toError : Link (Except LinkError α)) : Link _)

/-- What a name of the blocks `bs` refers to: `none` when none of them has
it, and `some none` when it hides the names of the file. A name with one of its
own (`redeclaredName`) is left as that one is, like a name of the prelude. -/
def lookupLocal (r : ReadModule) (n : Name) : List Block → Link (Option (Option Entity))
  | [] => pure none
  | b :: bs => do
    let bound := (b.names.filter (·.1 == n)).map (·.2)
    let mut reachable : Option (List (List Name)) := none
    let mut got : Imported := {}
    for x in bound.reverse do
      match x with
      | .hidden | .parameter => return some none
      | .own n => return some (some (.prelude n))
      | .module m renamed line =>
        let found ← locate linkFuel r.found.file line m
        if renamed then return some (some (.module found.path []))
        reachable := some (reachable.getD [] ++ [m.parts.drop 1])
      | .name m k line =>
        let (e, inside) ← lookupName.member linkFuel r line m k false
        match got.add r.number e inside with
        | some i => got := i
        | none => linkFail r.found.file line s!"import of '{n}' is ambiguous"
    if let some subs := reachable then return some (some (.module [n] (subs.filter (!·.isEmpty))))
    if let some e := got.entity then return some (some e)
    for (m, line) in b.stars do
      let found ← locate linkFuel r.found.file line m
      if let some e ← lookupName linkFuel found n true [] then return some (some e)
    lookupLocal r n bs

/-- Notes that the name `x`, in the blocks `bs`, is resolved, with the extensions
that this gives its file, or the function whose import it is. -/
def noteShown (bs : List Block) (x : Name) : Walk Unit := do
  let s := (← get).shown
  unless s.active do return
  let r ← read
  let keep (line : Nat) (got : ShownExtensions × List Name) : Walk Unit :=
    modify ({ · with shown := { got.1 with inner := ((r.number, line, x), got.2) :: got.1.inner } })
  for b in bs do
    match b.names.lookup x with
    | some (.name m n line) =>
      if (s.inner.lookup (r.number, line, x)).isNone then keep line (← givenExtensions linkFuel s r line m n)
      return
    | some _ => return
    | none =>
      for (m, line) in b.stars do
        if (s.inner.lookup (r.number, line, x)).isSome then return
        if let some got ← starredExtensions linkFuel s r line m x then return ← keep line got
  let s ← resolveShown linkFuel s r x
  modify ({ · with shown := s })

/-- Notes the names that the imports in the functions of the main file take and that nothing
has needed, after the bodies of all its functions. -/
def noteWaiting : Walk Unit := do
  let r ← read
  for (line, x, m, n) in (← get).shown.waiting.reverse do
    let s := (← get).shown
    if (s.inner.lookup (r.number, line, x)).isNone then
      let (s, es) ← givenExtensions linkFuel s r line m n
      modify ({ · with shown := { s with inner := ((r.number, line, x), es) :: s.inner } })

/-- The name that the method `m` of a call in the blocks `bs` gets, whose other
tokens start with `after`: one that says which extensions the call sees. -/
def shownMethod (bs : List Block) (m : Name) (after : List Token) : Walk Name := do
  unless (← get).shown.active && strategyMethods.contains m && after.head?.any (·.tok == .sym "(") do return m
  for x in conditionWords after do noteShown bs x
  let r ← read
  let s := (← get).shown
  let mut es ← fileExtensions s r
  for b in bs do
    for (m, line) in b.stars do
      es := es ++ (← givenExtensions linkFuel s r line m "").2 ++
        (s.inner.filter fun ((k, l, _), _) => k == r.number && l == line).flatMap (·.2)
    for (x, n) in b.names do
      if let .name _ _ line := n then es := es ++ (s.inner.lookup (r.number, line, x)).getD []
  let known := es.filter strategyTypes.contains
  unless known.isEmpty do
    modify fun s => { s with shown := { s.shown with used := true }, library := known ++ s.library }
  return seenMethod m es

/-- What the member `n` of the module at `path` is, through which the
modules at `reachable` inside it can be reached, for a use at the line `line`
of `file`. -/
def moduleMember (file : List Name) (line : Nat) (path : List Name) (reachable : List (List Name)) (n : Name) :
    Link Entity := do
  let inside := reachable.filter (·.head? == some n)
  unless inside.isEmpty do return .module (path ++ [n]) ((inside.map (·.drop 1)).filter (!·.isEmpty))
  if path.head? == some "std" then
    let some e := libraryEntity path n
      | lacksName file line path n s!"package '{showPath path}' has no declaration '{n}'"
    return e
  let some found := (← read).find path | linkFail file line s!"unable to locate module '{showPath path}'"
  let some e ← lookupName linkFuel found n false []
    | linkFail file line s!"{if found.package then "package" else "module"} '{showPath path}' has no declaration '{n}'"
  return e

/-- The words that are no names in an expression. -/
def expressionWords : List Name :=
  ["and", "or", "not", "in", "is", "if", "else", "for", "as", "True", "False", "None", "Self", "_", "return",
   "raise", "raises", "where", "pass", "break", "continue", "assert", "del", "while", "elif", "try", "finally"]

/-- The words that are conventions before the name of a parameter or a
variable. -/
def conventionWords : List Name := ["mut", "out", "ref", "var", "deinit", "imm", "read", "owned"]

/-- Splits the tokens `ts` at the first one that `stop` holds of, outside
every bracket. -/
def splitOutside (stop : Tok → Bool) (depth : Nat) (acc : List Token) : List Token → List Token × List Token
  | [] => (acc.reverse, [])
  | t :: ts =>
    if depth == 0 && stop t.tok then (acc.reverse, t :: ts)
    else
      let depth := match t.tok with
        | .sym "(" | .sym "[" | .sym "{" => depth + 1
        | .sym ")" | .sym "]" | .sym "}" => depth - 1
        | _ => depth
      splitOutside stop depth (t :: acc) ts

/-- Splits the tokens after an open bracket at the bracket that closes it,
which starts the second part. -/
def splitGroup (ts : List Token) : List Token × List Token :=
  splitOutside (fun t => t == .sym ")" || t == .sym "]" || t == .sym "}") 0 [] ts

/-- The parts of `ts` between the tokens `sep` outside every bracket. -/
def splitParts (sep : Tok) : Nat → List Token → List (List Token)
  | 0, ts => [ts]
  | n + 1, ts =>
    match splitOutside (· == sep) 0 [] ts with
    | (p, _ :: rest) => p :: splitParts sep n rest
    | (p, []) => [p]

/-- The names among the tokens `ts` that a pattern binds. A word such as `mut`
is a convention only before a name or a bracket, and else a name itself. -/
def patternNames (ts : List Token) : List Name :=
  (ts.zip ((ts.drop 1).map (some ·.tok) ++ [none])).filterMap fun (t, next) => match t.tok with
    | .ident x =>
      let before := next.any fun
        | .ident _ | .sym "(" | .sym "[" => true
        | _ => false
      if conventionWords.contains x && before then none else some x
    | _ => none

/-- The names that the comprehensions directly inside a bracket bind, given
the tokens after it. -/
def comprehensionNames (ts : List Token) : List Name :=
  go ts.length (splitGroup ts).1
where
  go : Nat → List Token → List Name
    | 0, _ => []
    | n + 1, ts =>
      match (splitOutside (· == .ident "for") 0 [] ts).2 with
      | [] => []
      | _ :: rest =>
        let (target, rest) := splitOutside (· == .ident "in") 0 [] rest
        patternNames target ++ go n rest

/-- The name that a use of `e` at the line `line` becomes, and the tokens
after it: a module goes on through the names after it. -/
def followPath (line : Nat) : Nat → Entity → List Token → Walk (Name × List Token)
  | 0, _, rest => return ("_", rest)
  | fuel + 1, e, rest => do
    let r ← read
    let s ← get
    match e with
    | .declared k n =>
      if k != 0 then set { s with needed := (k, n) :: s.needed }
      return (joinedName s.mark k n, rest)
    | .prelude n => return (n, rest)
    | .library n =>
      set { s with library := n :: s.library }
      return (n, rest)
    | .unread n => return (← reportName ⟨r.found.file, line, .outside, s!"the name `{n}` of the library"⟩, rest)
    | .module path reachable =>
      match rest with
      | ⟨.sym ".", _⟩ :: ⟨.ident n, l⟩ :: rest' =>
        match ← attempt (moduleMember r.found.file l path reachable n) with
        | .ok e =>
          if s.shown.active then
            let shown ← resolveMember linkFuel s.shown path n
            modify ({ · with shown })
          followPath line fuel e rest'
        | .error e => return (← reportName e, rest')
      | _ =>
        if rest.head?.map (·.tok) != some (.sym "(") then return (moduleValueName (showPath path), rest)
        let e : LinkError := ⟨r.found.file, line, .moduleCall,
          s!"cannot use package name '{showPath path}' as a runtime value"⟩
        return (← reportName e, rest)

/-- What the name `n` refers to in the blocks `bs` and the file, or `none`
for a name to leave as it is. -/
def resolveName (bs : List Block) (n : Name) : Walk (Except LinkError (Option Entity)) := do
  let r ← read
  match ← attempt (lookupLocal r n bs) with
  | .error e => return .error e
  | .ok (some e) => return .ok e
  | .ok none => attempt (lookupName linkFuel r.found n false [])

/-- Whether a name among the tokens `ts` of an expression refers to nothing in
the blocks `bs` and the file, nor to what the library has. -/
def namesNothing (bs : List Block) (ts : List Token) : Walk Bool := do
  let mut prev : Option Tok := none
  for t in ts do
    if let .ident x := t.tok then
      unless prev == some (.sym ".") || expressionWords.contains x || inPrelude x || bs.any (·.names.any (·.1 == x)) do
        if (← resolveName bs x) matches .ok none | .error _ then return true
    prev := some t.tok
  return false

/-- The tokens `ts` of an expression, or of anything else that binds no name
of its own, with each name that a file declares renamed. A name before `=` in
brackets is that of a parameter of what stands before them. -/
def renameUses (bs : List Block) (ts : List Token) : Walk (List Token) := do
  let mut out : Array Token := #[]
  let mut rest := ts
  let mut prev : Option Tok := none
  let mut inner : List (List Name) := []
  let mut callees : List (Option Tok) := []
  let mark := (← get).mark
  let items := (← read).items
  let isFunction (t : Option Tok) := items.any fun i => match i.form with
    | .declares .function f => t == some (.ident f)
    | _ => false
  for _ in ts do
    let t :: after := rest | break
    rest := after
    let next := after.head?.map (·.tok)
    match t.tok with
    | .ident x =>
      let nextName := match next with
        | some (.ident y) => !expressionWords.contains y
        | _ => false
      -- `raises` is a word of the type of a function after its `)` or another
      -- word of it, and else a name.
      let word := expressionWords.contains x && (x != "raises" || prev.any fun
        | .sym ")" => true
        | .ident y => !expressionWords.contains y
        | _ => false)
      if prev == some (.sym ".") then
        out := out.push ⟨.ident (← shownMethod bs x after), t.line⟩
      else if x == "Self" && !bs.isEmpty && !bs.any (·.type) then
        out := out.push ⟨.ident (redeclaredName mark x), t.line⟩
      else if next == some (.sym "=") && inPrelude x && callees.head?.any isFunction then
        out := out.push ⟨.ident (redeclaredName mark x), t.line⟩
      else if word || (next == some (.sym "=") && !inner.isEmpty) ||
          (conventionWords.contains x && nextName) || inner.any (·.contains x) then
        out := out.push t
      else
        noteShown bs x
        match ← resolveName bs x with
        | .error e => out := out.push ⟨.ident (← reportName e), t.line⟩
        | .ok (some e) =>
          let (y, rest') ← followPath t.line ts.length e after
          out := out.push ⟨.ident y, t.line⟩
          rest := rest'
        | .ok none =>
          let known := importable.any (·.2.contains x) && !inPrelude x
          let y := if known && !(bs.any (·.names.any (·.1 == x))) then x ++ mark ++ "0_" else x
          out := out.push ⟨.ident y, t.line⟩
    | .sym "(" | .sym "[" | .sym "{" =>
      inner := comprehensionNames after :: inner
      callees := (if t.tok == .sym "[" then prev else none) :: callees
      out := out.push t
    | .sym ")" | .sym "]" | .sym "}" =>
      inner := inner.drop 1
      callees := callees.drop 1
      out := out.push t
    | _ => out := out.push t
    prev := some t.tok
  return out.toList

end MojoGrimoire.Parse
