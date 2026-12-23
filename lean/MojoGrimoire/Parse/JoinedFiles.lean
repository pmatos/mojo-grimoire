import MojoGrimoire.Parse.ModuleMembers
import MojoGrimoire.Parse.Subset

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
makes; the errors that names stand for; and each file read, with the lines
before its own. -/
structure JoinedFiles where
  tokens : List Token
  mark : String
  errors : List LinkError
  offsets : List (Nat × List Name)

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

/-- The tokens of the main file `r`: each declaration, and for a `from`
import whose name is wrong the error at its place, then those of its local
imports. -/
def joinMain (r : ReadModule) : Join (List Token) := do
  let mut out : Array Token := #[]
  for i in r.items do
    match i.form with
    | .declares .. => out := out ++ (← inFile r (renameItem i)).toArray
    | .imports (.names _ ns) =>
      for (n, k) in ns do
        match ← inFile r (attempt (lookupName linkFuel r.found (k.getD n) false [])) with
        | .ok (some (.declared f x)) => modify fun s => { s with needed := (f, x) :: s.needed }
        | .ok _ => pure ()
        | .error e => out := out ++ (errorItem i.line (← inFile r (reportName e))).toArray
    | .imports _ => pure ()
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
    let required := libraryRequired ++ (← getThe LinkState).read.flatMap fun (r, _) => requiredMethods r.items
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

/-- Joins the files of a program, or gives the error of reading its main
file. -/
def joinFiles (fs : ModuleFiles) : Except LinkError JoinedFiles := do
  let mark := freshMark (fs.nodes.filterMap fun
    | (_, .file source) => some source
    | _ => none)
  let source := (fs.text fs.main).getD ""
  let main : FoundModule := ⟨modulePathOf fs.main, fs.main, source, fs.main.getLast? == some initPart⟩
  let all : Join (List Token) := do
    let r ← readModule linkFuel main
    let own ← joinMain r
    let others ← joinOthers linkFuel { used := Std.HashSet.ofList (usedMembers own) }
    return own ++ others.toList.flatMap fun h => shiftLines h.file.offset h.all
  let (result, s) := ((all.run { mark }).run fs).run.run {}
  match result with
  | .error stop => throw stop.toError
  | .ok (tokens, w) =>
    let library := w.library.eraseDups.filterMap fun n =>
      (importable.find? (·.2.contains n)).map fun (m, _) =>
        let path := ((m.splitOn ".").flatMap fun x => [Tok.ident x, .sym "."]).dropLast
        ([Tok.ident "from"] ++ path ++ [Tok.ident "import", Tok.ident n, Tok.newline]).map (⟨·, 0⟩)
    return ⟨library.flatten ++ tokens, mark, w.errors.toList, s.read.map fun (r, _) => (r.offset, r.found.file)⟩

/-- The file and the line in it of the line `line` of the joined text. -/
def JoinedFiles.place (j : JoinedFiles) (line : Nat) : List Name × Nat :=
  match j.offsets.find? (·.1 < line) with
  | some (offset, file) => (file, line - offset)
  | none => ([], line)

/-- The error that the name `n` stands for, if it stands for one. -/
def JoinedFiles.errorOf (j : JoinedFiles) (n : Name) : Option LinkError :=
  (List.range j.errors.length).findSome? fun i => if errorName j.mark i == n then j.errors[i]? else none

/-- Parses the joined text into a program of the subset, as `parseSubset`
does the text of one file. -/
def JoinedFiles.parse (j : JoinedFiles) : Except ReadError Program := do
  let (raw, bodies, declared) ← (parseTokens j.tokens).mapError ReadError.syntax
  let raw := { raw with mark := j.mark }
  if let some o := firstOutside j.tokens raw bodies declared then throw (ReadError.outside o)
  pure (inferRaw raw)

end MojoGrimoire.Parse
