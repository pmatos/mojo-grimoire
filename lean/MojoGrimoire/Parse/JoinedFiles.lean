import MojoGrimoire.Parse.JoinedMain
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

/-- What the joining of the other files has so far: the declarations held,
in order; their files and names; and the members that the program uses, as its extensions do. -/
structure OtherFiles where
  held : Array Held := #[]
  names : List (Nat × Name) := []
  used : Std.HashSet Name := {}
  extended : Extended := {}

/-- The state `o` after the tokens `ts` joined the program. -/
def OtherFiles.using (o : OtherFiles) (ts : List Token) : Join OtherFiles := do
  let used := o.used.insertMany (usedMembers ts)
  let s ← get
  if s.views.isEmpty then return { o with used } else
  let views := viewsIn s.mark ts
  let names := views.filterMap fun i => (s.views[i]?).map (·.name)
  return { o with used := used.insertMany names, extended := { o.extended with views := o.extended.views.insertMany views } }

/-- Whether a file that the program has declarations of sees the extension number `e`, or a use in a
function of one. -/
def OtherFiles.sees (o : OtherFiles) (e : Nat) : Join Bool := do
  let s ← getThe LinkState
  let views := (← get).views
  if o.extended.views.any fun i => (views[i]?).any (·.extensions.contains e) then return true
  return (0 :: (o.names.map (·.1)).eraseDups).any fun f => (s.sees f).contains e

/-- Whether the program needs the member `m` of an extension of another file than the main one: a use
sees it, or it is one that a trait of the extension, among `required`, or the language may ask for. -/
def needsGiven (o : OtherFiles) (required : List Name) (m : ExtensionMember) : Join Bool := do
  let views := (← get).views
  let seen := o.extended.views.any fun i => (views[i]?).any fun v => v.name == m.name && v.extensions.contains m.extension.number
  let special := m.name.startsWith "__" && m.name.endsWith "__" && !["__deinit__", "__del__"].contains m.name &&
    !Check.methodOnlyOperator m.name
  return seen || special || !m.extension.parts.traits.isEmpty && required.contains m.name

/-- The declarations of the other files that the program needs, in passes
until nothing new is needed. A pass goes through the files that are read when it
starts, and then through the members that are needed. After it comes each file that was read
during it, `next`, and again the members needed by then. Of the files before it, such a step takes
only structs. `new` says whether anything was new since the last pass through all files. -/
def joinOthers : Nat → OtherFiles → (next : Nat := 0) → (new : Bool := false) → Join OtherFiles
  | 0, o, _, _ => return o
  | n + 1, o, next, new => do
    let mut o := o
    let mut new := new
    let count := (← getThe LinkState).read.length
    for k in (List.range (if next == 0 then count else next + 1)).drop 1 do
      let files := (← getThe LinkState).read
      if let some (r, _) := files[files.length - 1 - k]? then
        let already := o.names
        let mut e := extensionNumber k 0
        for i in r.items do
          match i.form with
          | .declares kind x =>
            if (k ≥ next || kind matches .struct) && (← get).needed.contains (k, x) && !already.contains (k, x) then
              let h ← inFile r (holdItem i)
              o ← { o with held := o.held.push h, names := (k, x) :: o.names }.using h.tokens
              new := true
          | .extends _ =>
            if k ≥ next && !o.extended.extensions.any (·.number == e) && (← o.sees e) then
              if let some found ← inFile r (findExtension i (e - extensionNumber k 0)) then
                let head ← inFile r (extensionHead found)
                if !found.parts.traits.isEmpty then
                  if let some at_ := found.structAt then modify fun s => { s with needed := at_ :: s.needed }
                o := { o with
                  held := o.held.push { tokens := head, file := r, head := some e } ++
                    ((← inFile r (libraryItems found)).map fun ts => ({ tokens := ts, file := r } : Held)).toArray
                  extended := { o.extended with extensions := o.extended.extensions ++ [found], members := o.extended.members ++ if found.libraryTarget?.isSome then [] else found.membersOf } }
                new := true
            e := e + 1
          | .imports _ => pure ()
    let required := libraryRequired ++ (if (← get).library.contains "Strategy" then strategyMembers else []) ++ (← getThe LinkState).read.flatMap fun (r, _) => requiredMembers r.items
    let mut held := o.held
    let order := (← get).needed.reverse.zipIdx.foldl (fun m (x, i) => m.insertIfNew x i) (∅ : Std.HashMap (Nat × Name) Nat)
    let turn (h : Held) := (h.struct.bind fun x => order[(h.file.number, x)]?).getD 0
    for (h, at_) in o.held.toList.zipIdx.mergeSort (fun a b => turn a.1 ≤ turn b.1) do
      let mut members := #[]
      for m in h.members do
        if m.joined.isNone && needsMember o.used.contains required h.conforms m then
          let (ts, _) ← inFile h.file (renameLines none [h.body] m.written)
          members := members.push { m with joined := some ts }
          o ← o.using ts
          new := true
        else members := members.push m
      held := held.set! at_ { h with members := members.toList }
    o := { o with held }
    let mut given := #[]
    for m in o.extended.members do
      if m.joined.isNone && (← needsGiven o required m) then
        let ts ← inFile m.extension.file (joinedMember m.extension m.written)
        given := given.push { m with joined := some (shiftLines m.extension.file.offset ts) }
        o ← o.using ts
        new := true
      else given := given.push m
    o := { o with extended := { o.extended with members := given.toList } }
    let after := if next == 0 then count else next + 1
    if after < (← getThe LinkState).read.length then joinOthers n o after new
    else if new then joinOthers n o else return o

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
  let extended := (sources.filter fun s => (s.splitOn "__extension").length > 1).flatMap fun s =>
    (fileItems s).items.flatMap Item.extensionMembers
  let targets := if extended.isEmpty then [] else sources.flatMap fun s => (fileItems s).items.filterMap fun i => match i.form with
    | .extends x => some x
    | _ => none
  let owned := if targets.isEmpty then [] else sources.flatMap fun s => (fileItems s).items.flatMap fun i => match i.form with
    | .declares .struct x => if targets.contains x then (structNamesOf i).members.map fun (m, _) => (m, x) else []
    | _ => []
  let all : Join (List Token) := do
    let r ← readModule linkFuel main
    let (own, x) ← joinMain r
    let start : OtherFiles ← { extended := x : OtherFiles }.using (own.flatMap (·.tokens) ++ x.members.flatMap (·.joined.getD []))
    let others ← joinOthers linkFuel start
    let held := others.held.toList.map fun h =>
      { tokens := shiftLines h.file.offset h.all, struct := h.struct.map (h.file.number, ·), head := h.head }
    joinExtensions (own ++ held) others.extended
  let (result, s) := ((all.run { mark, extended := extended.eraseDups, owned := owned.eraseDups, shown := { active := namesStrategies sources } }).run fs).run.run {}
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
  let all : Join (List Token) := do
    let (items, _) ← joinMain (← readModule linkFuel main)
    return items.flatMap (·.tokens)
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
