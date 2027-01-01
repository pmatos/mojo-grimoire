import MojoGrimoire.Parse.JoinedExtensions
import MojoGrimoire.Parse.LibraryExtensions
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
  let name := joinedName mark r.number (importedCheck mark full n)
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
    let entries := ((splitParts (.sym ",") rest.length (splitGroup rest).1).filter fun e => e.head?.any (·.tok != .ident "not")).map
      (·.takeWhile (·.tok != .ident "where"))
    let traits := (entries.intersperse [⟨.sym "&", line⟩]).flatten
    let bounds ← renameUses [] traits
    if bounds.isEmpty then return []
    return function (at_ [.ident "def", .ident name, .sym "[", .ident "T", .sym ":"] ++ bounds ++
      at_ [.sym "]", .sym "(", .sym ")"])
  | _, _ => return []

/-- The struct item `i` of the main file as its turn reads it. What its members resolve does not add to
the extensions that the declarations after it see, since they have their turn later. -/
def readStruct (i : Item) : Walk (List Token) := do
  let before ← getThe LinkState
  let ts ← renameItem i
  if !(← get).extended.isEmpty then
    modifyThe LinkState fun s => { s with added := before.added, followed := before.followed, headed := before.headed }
  return ts

/-- The struct whose tokens are `ts` with its methods and constants as `later` has them, which are the
same tokens read once more, after the other declarations of the file. The constants named in `early` were
needed before and stay as they are. -/
def withLaterMembers (ts later : List Token) (early : List Name) : List Token :=
  let pieces (ts : List Token) :=
    let own := afterDecorators ts.length ts
    let head := ts.take (ts.length - own.length) ++ own.takeWhile (·.tok != .newline)
    (head, fileScopePieces 0 [] ((ts.drop (head.length + 2)).dropLast))
  if !(ts.getLast?.any (·.tok == .dedent)) then later else
  let (head, first) := pieces ts
  let (_, second) := pieces later
  if first.length != second.length then later else
  head ++ (ts.drop head.length).take 2 ++ ((first.zip second).flatMap fun (a, b) =>
    if a.head?.any (·.tok == .ident "var") || (memberKind a).any fun (x, method) => !method && early.contains x then a else b) ++ ts.drop (ts.length - 1)

/-- The names of members that the declaration `i` uses. -/
def memberUses (i : Item) : List Name :=
  (i.tokens.zip (i.tokens.drop 1)).filterMap fun (t, u) => match t.tok, u.tok with
    | .sym ".", .ident x => some x
    | _, _ => none

/-- The constants of the main file `r` that the declaration `i` needs and that stand after it, in `rest`, with what
these need, each read where `i` is: what an import between the two adds does not count for them (#2503). -/
def readNeeded (r : ReadModule) : Nat → Item → List Item → List (Name × List Token) → Join (List (Name × List Token))
  | 0, _, _, early => return early
  | n + 1, i, rest, early => do
    let mut early := early
    for c in rest do
      if let .declares .constant x := c.form then
        if !(early.any (·.1 == x)) && i.tokens.any (·.tok == .ident x) then
          early ← readNeeded r n c rest early
          let ts ← inFile r (renameItem c)
          early := (x, ts) :: early
    return early

/-- The main file `r`: each declaration; at the first extension the heads of all; for each name of a
`from` import what is checked there (`importTurn`), or the error at its place
when the name is wrong; then the errors of its local imports. With them come the extensions. -/
def joinMain (r : ReadModule) : Join (List JoinedItem × Extended) := do
  let mut out : Array JoinedItem := #[]
  let mut lines := 0
  let mut extensions : List FoundExtension := []
  let mut early : List (Name × List Token) := []
  let mut given : List (Nat × Name × List Token) := []
  let mut used : List Name := []
  let lastImport := r.items.length - (r.items.reverse.takeWhile fun i => !(i.form matches .imports (.names ..))).length
  let extending := !(← get).extended.isEmpty
  for (i, k) in r.items.zipIdx do
    let mut made : List JoinedItem := []
    if extending && k < lastImport && i.form matches .declares .function _ | .declares .constant _ then
      early ← readNeeded r r.items.length i (r.items.drop (k + 1)) early
      let names := memberUses i
      used := used ++ names
      for e in extensions do
        for m in e.membersOf do
          if !m.method && names.contains m.name && !given.any fun (n, x, _) => n == e.number && x == m.name then
            given := (e.number, m.name, ← inFile r (joinedMember e m.written)) :: given
    match i.form with
    | .declares .struct x => made := [{ tokens := ← inFile r (readStruct i), struct := some (0, x) }]
    | .declares _ x => made := [{ tokens := ← (early.lookup x).elim (inFile r (renameItem i)) pure }]
    | .extends _ =>
      if extensions.isEmpty then
        extensions := turnsOf (← inFile r findExtensions)
        for e in extensions do made := made ++ [{ tokens := ← inFile r (extensionHead e), head := some e.number }]
    | .imports (.names _ ns) =>
      for (n, k) in ns do
        match ← inFile r (attempt (lookupName linkFuel r.found (k.getD n) false [])) with
        | .ok (some (.declared f x)) =>
          modify fun s => { s with needed := (f, x) :: s.needed }
          if let some (file, _) := (← getThe LinkState).read.find? (·.1.number == f) then
            if f != 0 then
              for d in file.items do
                if let .declares _ y := d.form then
                  if y == x then
                    if !(← get).extended.isEmpty then inFile file (resolveSignature file d)
                    let turn ← inFile file (importTurn i.line (lines + (made.map (·.tokens.length)).sum) d)
                    made := made ++ [{ tokens := turn }]
              -- What the names in the signature add to the other file is there too.
              if let .imports (.names m _) := i.form then
                if let .ok found ← inFile r (attempt (locate linkFuel r.found.file i.line m)) then
                  modifyThe LinkState (·.adding r.number found)
        | .ok _ => pure ()
        | .error e => made := made ++ [{ tokens := errorItem i.line (← inFile r (reportName e)) }]
    | .imports _ => pure ()
    out := out ++ made.toArray
    lines := lines + (made.map (·.tokens.length)).sum
  let mut x : Extended := { extensions }
  let mark := (← get).mark
  if !(← get).extended.isEmpty then
    for (i, k) in out.zipIdx do
      if let some (_, name) := i.struct then
        if let some item := r.items.find? (·.form == .declares .struct name) then
          out := out.set! k { i with tokens := withLaterMembers i.tokens (← inFile r (renameItem item)) used }
    for e in extensions do
      for ts in ← inFile r (libraryItems e) do out := out.push { tokens := ts }
      if e.libraryTarget?.isSome then continue
      for m in e.membersOf do
        let before := given.findSome? fun (n, y, ts) => if n == e.number && y == m.name && !m.method then some ts else none
        x := { x with members := x.members ++ [{ m with joined := some (← before.elim (inFile r (joinedMember e m.written)) pure) }] }
    x := out.foldl (init := x) fun x i => x.using mark i.tokens
    x := x.members.foldl (init := x) fun x m => x.using mark (m.joined.getD [])
  for e in (← get).late do
    let s ← get
    let line := (s.errors[e]?.map (·.line)).getD 0
    out := out.push { tokens := errorItem line (errorName s.mark e) }
  return (out.toList, x)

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
until nothing new is needed. -/
def joinOthers : Nat → OtherFiles → Join OtherFiles
  | 0, o => return o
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
        let mut e := extensionNumber k 0
        for i in r.items do
          match i.form with
          | .declares _ x =>
            if (← get).needed.contains (k, x) && !already.contains (k, x) then
              let h ← inFile r (holdItem i)
              o ← { o with held := o.held.push h, names := (k, x) :: o.names }.using h.tokens
              new := true
          | .extends _ =>
            if !o.extended.extensions.any (·.number == e) && (← o.sees e) then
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
      k := k + 1
    let required := libraryRequired ++ (← getThe LinkState).read.flatMap fun (r, _) => requiredMembers r.items
    let mut held := #[]
    for h in o.held do
      let mut members := #[]
      for m in h.members do
        if m.joined.isNone && needsMember o.used.contains required h.conforms m then
          let (ts, _) ← inFile h.file (renameLines none [h.body] m.written)
          members := members.push { m with joined := some ts }
          o ← o.using ts
          new := true
        else members := members.push m
      held := held.push { h with members := members.toList }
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
    if new then joinOthers n o else return o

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
  let (result, s) := ((all.run { mark, extended := extended.eraseDups, owned := owned.eraseDups }).run fs).run.run {}
  match result with
  | .error stop => throw stop.toError
  | .ok (tokens, w) =>
    let library := w.library.eraseDups.filterMap fun n =>
      (importable.find? (·.2.contains n)).map fun (m, _) =>
        let path := ((m.splitOn ".").flatMap fun x => [Tok.ident x, .sym "."]).dropLast
        ([Tok.ident "from"] ++ path ++ [Tok.ident "import", Tok.ident n, Tok.newline]).map (⟨·, 0⟩)
    return ⟨library.flatten ++ tokens, mark, w.errors.toList, s.read.map fun (r, _) => (r.offset, r.found.file),
      (List.range s.read.length).map fun k =>
        let file := ((s.read.find? (·.1.number == k)).map (·.1.found.file)).getD []
        if k == 0 then file.getLast?.getD "" else ".".intercalate file⟩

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
def JoinedFiles.parse (j : JoinedFiles) : Except ReadError Program := do
  let (raw, bodies, declared) ← (parseTokens j.tokens).mapError (firstError j.mark j.modules j.tokens)
  subsetProgram j.tokens { raw with mark := j.mark, modules := j.modules } bodies declared

end MojoGrimoire.Parse
