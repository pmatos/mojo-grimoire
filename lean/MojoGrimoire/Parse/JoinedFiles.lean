import MojoGrimoire.Parse.ModuleMembers
import MojoGrimoire.Parse.Subset
import MojoGrimoire.Parse.FirstError

/-!
A program of several files as one (#1817).

The program holds every declaration of the main file, and of the other
files each declaration that the program needs: that a `from` import of the
main file names, or that a declaration it holds uses, through any number of
files. The declarations of the main file come first, in the order of its
text. Then come the others, in passes until nothing new is needed: each pass
goes through the files in the order in which they were first read, and
through each file in the order of its text, and then through the members of
the structs that are needed by then.

Each declaration but `main` takes the number of its file into its name
(`joinedName`), so that two files may declare one name, and a program's own
name never hides one that another file takes from the prelude.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- The files of a program joined into one text: its tokens, the lines of
each file after those of the files read before it; the mark of the names it
makes; the errors that names stand for; each file read, with the lines before
its own; and the files' names as modules, by their numbers. The main file is the
module of its own name in whatever directory it lies. -/
structure JoinedFiles where
  tokens : List Token
  mark : String
  errors : List LinkError
  offsets : List (Nat × List Name)
  modules : List String

/-- The mark for the names of files of the texts `sources`: `__`, or more
underscores, so that no text has it before a digit. -/
def freshMark (sources : List String) : String :=
  let longest (s : String) : Nat :=
    (s.foldl (init := (0, 0)) fun (run, best) c =>
      if c == '_' then (run + 1, best) else (0, if c.isDigit then max run best else best)).2
  let most := (sources.map longest).foldl max 0
  String.ofList (List.replicate (max 2 (most + 1)) '_')

/-- Moves the tokens `ts` down by `n` lines. -/
def shiftLines (n : Nat) (ts : List Token) : List Token :=
  if n == 0 then ts else ts.map fun t => { t with line := t.line + n }

/-- The declaration that stands for the error named `e` at the line `line`:
a function that uses the name. -/
def errorItem (line : Nat) (e : Name) : List Token :=
  ([Tok.ident "def", .ident ("import" ++ e), .sym "(", .sym ")", .sym ":"].map (⟨·, line⟩)) ++
    useOf line e ++ [⟨.newline, line⟩]

/-- The state of the joining: that of the lookup and of the renaming, and
the declarations that the program holds, by file and name. -/
abbrev Join := StateT WalkState Link

/-- Runs the renaming `w` in the file `r`. -/
def inFile {α : Type} (r : ReadModule) (w : Walk α) : Join α := w.run r

/-- What a `from` import of the main file checks at its place of the
declaration `i` of the file that is read: the value of a constant, the
signature of a function, or the traits of a struct. Each stands as a
declaration of its own, the `n`th (`importedCheck`): a constant at the line
`line` of the import, and any other at its own line. -/
def importTurn (line n : Nat) (i : Item) : Walk (List Token) := do
  let .declares kind x := i.form | return []
  let mark := (← get).mark
  let r ← read
  let full := joinedName mark r.number x
  let name := importedCheck mark full n
  let at_ (ts : List Tok) : List Token := ts.map (⟨·, line⟩)
  let body := at_ [.ident "while", .ident "True", .sym ":", .ident "pass", .newline, .dedent]
  let function (header : List Token) : List Token :=
    (header ++ at_ [.sym ":", .newline, .indent 4] ++ body).map (⟨·.tok, r.offset + i.line⟩)
  match kind, (afterDecorators i.tokens.length i.tokens).drop 1 with
  | _, [] => return []
  | .constant, _ :: rest =>
    if rest.head?.map (·.tok) == some (.sym "[") then return []
    return at_ [.ident "comptime", .ident name, .sym "=", .ident full, .newline]
  | .function, ⟨.ident y, _⟩ :: rest =>
    if x != y then return []
    let header := at_ [.ident "def", .ident x] ++ (splitOutside (· == .sym ":") 0 [] rest).1
    return function (← renameLines (some fun _ => name) [] (header ++ at_ [.newline])).1.dropLast
  | .struct, _ :: ⟨.sym "(", _⟩ :: rest =>
    let traits := (splitGroup rest).1.map fun t => if t.tok == .sym "," then { t with tok := .sym "&" } else t
    let bounds ← renameUses [] traits
    if bounds.isEmpty then return []
    return function (at_ [.ident "def", .ident name, .sym "[", .ident "T", .sym ":"] ++ bounds ++
      at_ [.sym "]", .sym "(", .sym ")"])
  | _, _ => return []

/-- The tokens of the main file `r`: each declaration; for each name of a
`from` import what is checked there (`importTurn`), or the error at its place
when the name is wrong; then the errors of its local imports. -/
def joinMain (r : ReadModule) : Join (List Token) := do
  let mut out : Array Token := #[]
  let mut held : Array (Nat × Item) := #[]
  let note (x : Name) : Join Unit := inFile r (noteShown [] x)
  for i in r.items do
    match i.form with
    | .declares .struct _ =>
      if !(← get).shown.active then out := out ++ (← inFile r (renameItem i)).toArray else
        -- The methods of a struct are read after the rest of the file.
        for p in headerPaths i do inFile r do
          let shown ← resolvePath linkFuel (← get).shown r p
          modify ({ · with shown })
        held := held.push (out.size, i)
    | .declares .. => out := out ++ (← inFile r (renameItem i)).toArray
    | .imports (.names _ ns) =>
      for (n, k) in ns do
        match ← inFile r (attempt (lookupName linkFuel r.found (k.getD n) false [])) with
        | .ok (some (.declared f x)) =>
          note (k.getD n)
          modify fun s => { s with needed := (f, x) :: s.needed }
          if let some (file, _) := (← getThe LinkState).read.find? (·.1.number == f) then
            if f != 0 then
              for d in file.items do
                if let .declares _ y := d.form then
                  if y == x then out := out ++ (← inFile file (importTurn i.line out.size d)).toArray
        | .ok _ => note (k.getD n)
        | .error e => out := out ++ (errorItem i.line (← inFile r (reportName e))).toArray
    | .imports _ => pure ()
  if !held.isEmpty then
    let mut whole : Array Token := #[]
    let mut start := 0
    for (k, i) in held do
      whole := whole ++ out.extract start k ++ (← inFile r (renameItem i)).toArray
      start := k
    out := whole ++ out.extract start out.size
  inFile r noteWaiting
  for e in (← get).late do
    let s ← get
    let line := (s.errors[e]?.map (·.line)).getD 0
    out := out ++ (errorItem line (errorName s.mark e)).toArray
  return out.toList

/-- What the joining of the other files has so far: the declarations held,
in order; their files and names; and the members that the program uses. -/
structure OtherFiles where
  held : Array Held := #[]
  names : List (Nat × Name) := []
  used : Std.HashSet Name := {}

/-- The declarations of the other files that the program needs, in passes
until nothing new is needed. -/
def joinOthers : Nat → OtherFiles → Join (Array Held)
  | 0, o => return o.held
  | n + 1, o => do
    let mut o := o
    let mut new := false
    let mut k := 1
    -- A file that is read during the pass is part of it.
    for _ in List.range 100000 do
      let files := (← getThe LinkState).read
      if k ≥ files.length then break
      if let some (r, _) := files[files.length - 1 - k]? then
        let already := o.names
        for i in r.items do
          if let .declares _ x := i.form then
            if (← get).needed.contains (k, x) && !already.contains (k, x) then
              let h ← inFile r (holdItem i)
              o := { held := o.held.push h, names := (k, x) :: o.names, used := o.used.insertMany (usedMembers h.tokens) }
              new := true
      k := k + 1
    let required := libraryRequired ++ (if (← get).library.contains "Strategy" then strategyMembers else []) ++ (← getThe LinkState).read.flatMap fun (r, _) => requiredMembers r.items
    let mut held := #[]
    for h in o.held do
      let mut members := #[]
      for m in h.members do
        if m.joined.isNone && needsMember o.used.contains required h.conforms m then
          let (ts, _) ← inFile h.file (renameLines none [h.body] m.written)
          members := members.push { m with joined := some ts }
          o := { o with used := o.used.insertMany (usedMembers ts) }
          new := true
        else members := members.push m
      held := held.push { h with members := members.toList }
    o := { o with held }
    if new then joinOthers n o else return o.held

/-- The import of each name of `names` that a module of the library has. -/
def libraryImports (names : List Name) : List Token :=
  (names.eraseDups.filterMap fun n =>
    (importable.find? (·.2.contains n)).map fun (m, _) =>
      let path := ((m.splitOn ".").flatMap fun x => [Tok.ident x, .sym "."]).dropLast
      ([Tok.ident "from"] ++ path ++ [Tok.ident "import", Tok.ident n, Tok.newline]).map (⟨·, 0⟩)).flatten

/-- Joins the files of a program, or gives the error of reading its main
file. -/
def joinFiles (fs : ModuleFiles) : Except LinkError JoinedFiles := do
  let sources := fs.nodes.filterMap fun
    | (_, .file source) => some source
    | _ => none
  let mark := freshMark sources
  let source := (fs.text fs.main).getD ""
  let main : FoundModule := ⟨modulePathOf fs.main, fs.main, source, fs.main.getLast? == some initPart⟩
  let all : Join (List Token) := do
    let r ← readModule linkFuel main
    let own ← joinMain r
    let others ← joinOthers linkFuel { used := Std.HashSet.ofList (usedMembers own) }
    return own ++ others.toList.flatMap fun h => shiftLines h.file.offset h.all
  let (result, s) := ((all.run { mark, shown := { active := namesStrategies sources } }).run fs).run.run {}
  match result with
  | .error stop => throw stop.toError
  | .ok (tokens, w) =>
    -- Where no call sees an extension, each names a method of the program or none.
    let tokens := if w.shown.used || !w.shown.active then tokens else tokens.map fun t => match t.tok with
      | .ident x => { t with tok := .ident (writtenMethod x) }
      | _ => t
    return ⟨libraryImports w.library ++ tokens, mark, w.errors.toList, s.read.map fun (r, _) => (r.offset, r.found.file),
      (List.range s.read.length).map fun k =>
        let file := ((s.read.find? (·.1.number == k)).map (·.1.found.file)).getD []
        if k == 0 then file.getLast?.getD "" else ".".intercalate file⟩

/-- The tokens of the program of the one file `file` with the text `source`, which keeps its
names, without its docstring, where each call of a method that an extension of `std.testing.prop` gives says which
of them it sees (`seenMethod`). None where no call sees one, or when the text cannot be read. -/
def shownTokens? (file : Name) (source : String) : Option (List Token) := do
  guard (namesStrategies [source])
  let lexed := lexAll source
  guard (firstFileError lexed).isNone
  let main : FoundModule := ⟨[file], [file], source, false⟩
  let all : Join (List Token) := do joinMain (← readModule linkFuel main)
  let (.ok (renamed, w), _) :=
    ((all.run { mark := freshMark [source], shown := { active := true } }).run ⟨[([file], .file source)], [file]⟩).run.run {} | none
  guard w.shown.used
  return libraryImports (w.library.filter strategyTypes.contains) ++ withStrategyCalls (strategyCalls renamed) (afterModuleDocstring lexed.tokens)

/-- The file and the line in it of the line `line` of the joined text. -/
def JoinedFiles.place (j : JoinedFiles) (line : Nat) : List Name × Nat :=
  match j.offsets.find? (·.1 < line) with
  | some (offset, file) => (file, line - offset)
  | none => ([], line)

/-- The error that the name `n` stands for, if it stands for one. -/
def JoinedFiles.errorOf (j : JoinedFiles) (n : Name) : Option LinkError :=
  (List.range j.errors.length).findSome? fun i => if errorName j.mark i == n then j.errors[i]? else none

/-- Parses the joined text into a program of the subset, or gives its first
error, as `readProgram` does the text of one file. -/
def JoinedFiles.parse (j : JoinedFiles) : Except ReadError Program :=
  readTokens j.mark j.modules j.tokens

end MojoGrimoire.Parse
