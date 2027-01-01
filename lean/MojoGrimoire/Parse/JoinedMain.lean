import MojoGrimoire.Parse.JoinedExtensions
import MojoGrimoire.Parse.LibraryExtensions
import MojoGrimoire.Parse.ModuleMembers

/-!
The main file of a program of several files (#1817): its declarations in the
order of its text, and what its imports check at their place.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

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
the extensions that the declarations after it see, since they have their turn later. In a program that
uses extensions of the library, only the names in its header count. -/
def readStruct (i : Item) : Walk (List Token) := do
  let r ← read
  if (← get).shown.active then
    for p in headerPaths i do
      let shown ← aside (resolvePath linkFuel (← get).shown r p)
      modify ({ · with shown })
    if (← get).extended.isEmpty then return []
  let before ← getThe LinkState
  let shown := (← get).shown
  let ts ← renameItem i
  modify ({ · with shown })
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
  let mut structs : Array (Nat × Item) := #[]
  let note (x : Name) : Join Unit := inFile r (noteShown [] x)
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
    | .declares .struct x =>
      made := [{ tokens := ← inFile r (readStruct i), struct := some (0, x) }]
      structs := structs.push (out.size, i)
    | .declares _ x => made := [{ tokens := ← (early.lookup x).elim (inFile r (renameItem i)) pure }]
    | .extends _ =>
      if extensions.isEmpty then
        extensions := turnsOf (← inFile r findExtensions)
        for e in extensions do made := made ++ [{ tokens := ← inFile r (extensionHead e), head := some e.number }]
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
                  if y == x then
                    if !(← get).extended.isEmpty then inFile file (resolveSignature file d)
                    let turn ← inFile file (importTurn i.line (lines + (made.map (·.tokens.length)).sum) d)
                    made := made ++ [{ tokens := turn }]
              -- What the names in the signature add to the other file is there too.
              if let .imports (.names m _) := i.form then
                if let .ok found ← inFile r (attempt (locate linkFuel r.found.file i.line m)) then
                  modifyThe LinkState (·.adding r.number found)
        | .ok _ => note (k.getD n)
        | .error e => made := made ++ [{ tokens := errorItem i.line (← inFile r (reportName e)) }]
    | .imports _ => pure ()
    out := out ++ made.toArray
    lines := lines + (made.map (·.tokens.length)).sum
  let mut x : Extended := { extensions }
  let mark := (← get).mark
  if extending || (← get).shown.active then
    for (k, item) in structs do
      let later ← inFile r (renameItem item)
      out := out.modify k fun i => { i with tokens := withLaterMembers i.tokens later used }
  if extending then
    for e in extensions do
      for ts in ← inFile r (libraryItems e) do out := out.push { tokens := ts }
      if e.libraryTarget?.isSome then continue
      for m in e.membersOf do
        let before := given.findSome? fun (n, y, ts) => if n == e.number && y == m.name && !m.method then some ts else none
        x := { x with members := x.members ++ [{ m with joined := some (← before.elim (inFile r (joinedMember e m.written)) pure) }] }
    x := out.foldl (init := x) fun x i => x.using mark i.tokens
    x := x.members.foldl (init := x) fun x m => x.using mark (m.joined.getD [])
  inFile r noteWaiting
  for e in (← get).late do
    let s ← get
    let line := (s.errors[e]?.map (·.line)).getD 0
    out := out.push { tokens := errorItem line (errorName s.mark e) }
  return (out.toList, x)

end MojoGrimoire.Parse
