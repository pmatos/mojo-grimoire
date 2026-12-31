import MojoGrimoire.Parse.ExtensionMethods
import MojoGrimoire.Parse.LibraryClashes

/-!
The extensions of the files of a program, before they are parsed (#2503).

The members of an extension are read among those of its struct, each with the number of its
extension (`MojoGrimoire.Core.extensionDecorator`), after its bare names have become what they
mean there: an own member, or a parameter of the struct. At the turn of the first extension of a
file stands a head for each of them, a function that has the errors that the extension has before
its members are looked at.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- The parts of the declaration of an extension: the lists after its name, and the lines of its
body, with whether they stand on the line of its `:`. -/
structure ExtensionParts where
  brackets : Bool := false
  inline : Bool := false
  traits : List Token := []
  members : List (List Token) := []

/-- Splits the tokens `ts` of an extension, from its `__extension`. -/
def extensionParts (ts : List Token) : ExtensionParts := Id.run do
  let mut parts : ExtensionParts := {}
  let mut rest := ts.drop 2
  if rest.head?.any (·.tok == .sym "[") then
    parts := { parts with brackets := true }
    rest := (splitGroup (rest.drop 1)).2.drop 1
  if rest.head?.any (·.tok == .sym "(") then
    let (traits, after) := splitGroup (rest.drop 1)
    parts := { parts with traits }
    rest := after.drop 1
  let body := rest.drop 1
  if body.head?.any (·.tok == .newline) then
    let members := joinDecorators (fileScopePieces 0 [] (body.drop 2).dropLast)
    return { parts with members }
  return { parts with inline := true, members := fileScopePieces 0 [] body }

/-- What the struct of the item `i` declares: its parameters, its traits, and its members, each with
whether it is a method. For a trait, `defaults` are the members that a struct takes from it. -/
structure StructNames where
  params : List Name := []
  traits : List Name := []
  members : List (Name × Bool) := []
  defaults : List (Name × Bool) := []

@[inherit_doc StructNames]
def structNamesOf (i : Item) : StructNames := Id.run do
  let ts := afterDecorators i.tokens.length i.tokens
  let mut rest := ts.drop 2
  let mut params : List Name := []
  if rest.head?.any (·.tok == .sym "[") then
    let (group, after) := splitGroup (rest.drop 1)
    params := bracketNames group
    rest := after.drop 1
  let mut traits : List Name := []
  if rest.head?.any (·.tok == .sym "(") then
    let (group, after) := splitGroup (rest.drop 1)
    traits := ((splitParts (.sym ",") group.length group).filter fun e =>
      !e.any fun t => t.tok == .ident "where" || t.tok == .ident "not").flatMap listedNames
    rest := after.drop 1
  let body := (splitOutside (· == .sym ":") 0 [] rest).2.drop 1
  let body := if body.head?.any (·.tok == .newline) then (body.drop 2).dropLast else body
  let lines := (joinDecorators (fileScopePieces 0 [] body)).flatMap fun line =>
    if (memberKind line).any (·.2) then [line] else splitParts (.sym ";") line.length line
  let members := lines.flatMap fun line => match memberKind line with
    | some m => [m]
    | none => match (afterDecorators line.length line).map (·.tok) with
      | Tok.ident "var" :: rest => (patternNames ((rest.takeWhile (· != .sym ":")).map (⟨·, 0⟩))).map (·, false)
      | _ => []
  let given (line : List Token) : Bool := match (line.filter fun t => t.tok != .newline && !(t.tok matches .dedent)).getLast? with
    | some t => t.tok != .sym "..." && line.any fun t => t.tok == .sym "=" || (memberKind line).any (·.2)
    | none => false
  return { params, traits, members, defaults := (lines.filter given).filterMap memberKind }

/-- The members that the struct with the names `s`, of the file `file`, takes from its traits: their defaults, and `copy`
from those of the prelude. -/
def takenDefaults (file : ReadModule) (s : StructNames) : Walk (List (Name × Bool)) := do
  let own ← s.traits.mapM fun t => do match ← attempt (lookupName linkFuel file.found t false []) with
    | .ok (some (.declared f x)) =>
      let of := ((← getThe LinkState).read.find? (·.1.number == f)).bind fun (r, _) => r.items.find? (·.form == .declares .trait x)
      pure (((of.map structNamesOf).map (·.defaults)).getD [])
    | .ok (some (.prelude "Copyable")) | .ok (some (.prelude "ImplicitlyCopyable")) => pure [("copy", true)]
    | _ => pure []
  return own.flatten

/-- An extension of a file that is read: its number, its file, its name for the struct, what that name
means, and what the struct declares when a file of the program declares it. -/
structure FoundExtension where
  number : Nat
  file : ReadModule
  item : Item
  written : Name
  parts : ExtensionParts
  target : Except LinkError (Option Entity)
  struct : StructNames := {}

/-- The name in the joined program of the head of the extension number `k`. -/
def headName (mark : String) (k f : Nat) : Name := s!"extension{k}{mark}{f}"

/-- The extension `i` of the file being read, the `k`th of it. -/
def findExtension (i : Item) (k : Nat) : Walk (Option FoundExtension) := do
  let r ← read
  let .extends written := i.form | return none
  let number := extensionNumber r.number k
  modifyThe LinkState fun s => { s with headed := number :: s.headed }
  let target ← attempt (lookupName linkFuel r.found written false [])
  let mut struct : StructNames := {}
  if let .ok (some (.declared f x)) := target then
    if let some (file, _) := (← getThe LinkState).read.find? (·.1.number == f) then
      if let some s := file.items.find? (·.form == .declares .struct x) then
        let names := structNamesOf s
        struct := { names with members := names.members ++ (← takenDefaults file names) }
  let parts := extensionParts (afterDecorators i.tokens.length i.tokens)
  match target with
  | .ok (some (.prelude x)) | .ok (some (.library x)) =>
    struct := { members := libraryClashes x (parts.members.filterMap memberKind) }
  | _ => pure ()
  return some { number, file := r, item := i, written, parts, target, struct }

/-- The extensions of the file being read. -/
def findExtensions : Walk (List FoundExtension) := do
  let is := (← read).items.filter (·.form matches .extends _)
  (is.zipIdx.filterMapM fun (i, k) => findExtension i k)

/-- The struct of the program that the extension `e` extends, by its file and its name. -/
def FoundExtension.structAt (e : FoundExtension) : Option (Nat × Name) :=
  match e.target with
  | .ok (some (.declared f x)) => some (f, x)
  | _ => none

/-- Whether the extension `e` calls its struct by another name than its own. Then its members are
checked, and no use finds them. -/
def FoundExtension.isLost (e : FoundExtension) : Bool :=
  e.structAt.any (·.2 != e.written)

/-- The block of the body of the extension `e`: its own members and the parameters of the struct
are the names that a member writes after `Self.`. -/
def FoundExtension.block (e : FoundExtension) : Walk Block := do
  let mark := (← get).mark
  let members ← (e.parts.members.filterMap memberKind).eraseDups.mapM fun (x, method) => do
    let name ← useView { name := x, extensions := [e.number], own := false }
    -- A function called by its name alone tells nothing of the parameters of the struct.
    let owner := match e.structAt with
      | some (f, s) => if method && !e.struct.params.isEmpty then joinedName mark f s else "Self"
      | none => "Self"
    pure (x, LocalBinding.own (owner ++ "." ++ name))
  return { type := true, extension := true, names := members ++ e.struct.params.map fun x => (x, LocalBinding.own ("Self." ++ x)) }

/-- The member `m` of the extension `e` as it stands among those of the struct. -/
def joinedMember (e : FoundExtension) (m : List Token) : Walk (List Token) := do
  let mark := (← get).mark
  let (ts, _) ← renameLines none [← e.block] (besideCopies (withoutOuterParams e.struct.params m))
  let ts := splitSelf ts
  let line := (ts.head?.map (·.line)).getD 0
  match memberKind m with
  | some (x, true) =>
    let isStatic := (m.take (m.length - (afterDecorators m.length m).length)).any (·.tok == .ident "staticmethod")
    let makes := firstIs "out" m
    let free := takesNoReceiver (· == e.written) (some e.struct.params) m
    let static := !isStatic && if x == "__init__" then makes && free else makes || free
    -- A function that makes a value called `self` is no initializer.
    let ts := if !(makes && static) then ts else typedOut "NoneType" (ts.map fun t => if t.tok == .ident "self" then { t with tok := .ident ("self" ++ mark ++ "o") } else t)
    let ts := if x == "__init__" && (static || isStatic) then named (freeInitName mark) ts
      else if !isStatic && (x == "copy" || (madeMethods.lookup x).any e.struct.traits.contains && !e.struct.members.any (·.1 == x)) then
        named (besideMadeName mark x) ts
      else ts
    return hiddenDecorator line extensionDecorator ([.int e.number] ++ if static then [.int 1] else []) ++
      (if static then [Tok.sym "@", .ident "staticmethod", .newline].map (⟨·, line⟩) else []) ++ ts
  | _ => return ts

/-- The line before the line `k` of the text `source` that is the last one with something on it. -/
def lineAbove (source : String) (k : Nat) : Nat :=
  let above := (source.splitOn "\n").take (k - 1)
  above.length - (above.reverse.takeWhile fun l => l.all Char.isWhitespace).length

/-- What is wrong with the shape of the extension `e`: a decorator, brackets, a list of traits with an empty entry
other than the last, a body that has no line, or a method on the line of the `:`. -/
def shapeError (e : FoundExtension) : Option (Nat × String) :=
  let start := (afterDecorators e.item.tokens.length e.item.tokens).head?
  if start != e.item.tokens.head? then some (lineAbove e.file.found.source e.item.line, "an extension takes no decorator") else
  if e.parts.brackets then some (e.item.line, "cannot specify parameter declarations on extensions") else
  let entries := splitParts (.sym ",") e.parts.traits.length e.parts.traits
  if entries.length > 1 && entries.dropLast.any (·.isEmpty) then some (e.item.line, "unexpected token in expression") else
  if e.parts.members.isEmpty && !e.parts.inline then some (e.item.line, "body must not be empty") else
  if e.parts.inline && e.parts.members.any fun m => m.head?.any fun t => t.tok == .ident "def" || t.tok == .sym "@" then
    some (e.item.line, "'def' statement must be on its own line")
  else none

/-- What is wrong in the body of the extension `e` before its members are looked at: a member that
is none, or one that has the name of another. -/
def bodyErrors (e : FoundExtension) : List LinkError := Id.run do
  let file := e.file.found.file
  let mut errors : List LinkError := ((shapeError e).map fun (line, why) => ⟨file, line, .syntax, why⟩).toList
  let params := match e.target with
    | .ok (some (.prelude x)) | .ok (some (.library x)) => libraryParamNames x
    | _ => e.struct.params
  let mut seen : List (Name × Bool) := e.struct.members ++ params.map (·, false)
  for m in e.parts.members do
    let line := (((afterDecorators m.length m).head?).map (·.line)).getD 0
    match memberKind m with
    | some (x, method) =>
      if seen.any fun (y, k) => x == y && !(k && method) then
        errors := errors ++ [⟨file, line, .duplicate, s!"invalid redefinition of '{x}'"⟩]
      seen := (x, method) :: seen
    | none => match m.map (·.tok) with
      | Tok.ident "pass" :: _ | Tok.sym "..." :: _ | [Tok.str _, Tok.newline] | [Tok.newline] => pure ()
      | [Tok.ident "comptime", Tok.newline] =>
        errors := errors ++ [⟨file, ((e.item.tokens.find? (·.line > line)).map (·.line)).getD line, .syntax, "expected a name"⟩]
      | _ => errors := errors ++ [⟨file, line, .syntax, "bare expressions must not appear within extensions"⟩]
  return errors

/-- The members of the extension `e` that the struct takes: those that no error in its body is
about, and the constants of a type of the library that have the name of a parameter of it. -/
def takenMembers (e : FoundExtension) : List (List Token) :=
  let wrong := (bodyErrors e).map (·.line)
  let ofLibrary (x : Name) : Bool := match e.target with
    | .ok (some (.prelude y)) | .ok (some (.library y)) => (libraryParamNames y).contains x
    | _ => false
  e.parts.members.filter fun m => match memberKind m with
    | some (x, method) => !(m.any fun t => wrong.contains t.line) || !method && ofLibrary x
    | none => false

/-- Whether `x` names a trait, or a constant, which may be one, in the file being read. -/
def namesTrait (x : Name) : Walk Bool := do
  match ← attempt (lookupName linkFuel (← read).found x false []) with
  | .ok (some (.declared f y)) =>
    pure <| (← getThe LinkState).read.any fun (r, _) => r.number == f &&
      r.items.any fun i => i.form == .declares .trait y || i.form == .declares .constant y
  | .ok (some (.prelude x)) | .ok (some (.library x)) => pure (Check.preludeTraits.contains x)
  | _ => pure false

/-- The traits that the extension `e` lists, as the program writes them, but for those that the
struct has itself. -/
def givenTraits (e : FoundExtension) : Walk (List (List Token)) := do
  let parts := (splitParts (.sym ",") e.parts.traits.length e.parts.traits).flatMap fun p =>
    if p.any fun t => t.tok == .sym "[" || t.tok == .sym "(" then [p] else splitParts (.sym "&") p.length p
  let known ← (parts.filter (!·.isEmpty)).filterM fun p => (namesOf p).allM namesTrait
  (known.filter fun p => !(namesOf p).any e.struct.traits.contains).mapM (renameUses [])
where
  namesOf (ts : List Token) : List Name := (listedNames ts).take 1

/-- The entries of the list of traits of the extension `e`, each with its error if only the list of a struct may
hold it, or none may. -/
def listedTraits (e : FoundExtension) : Walk (List (List Token × Option LinkError)) := do
  let entries := (splitParts (.sym ",") e.parts.traits.length e.parts.traits).filter (!·.isEmpty)
  entries.mapM fun p => do
    let line := (p.head?.map (·.line)).getD e.item.line
    let wrong (kind : LinkErrorKind) (why : String) := some (⟨e.file.found.file, line, kind, why⟩ : LinkError)
    let error ← match p.map (·.tok) with
      | Tok.ident "not" :: _ => pure (wrong .conformance "'not' conformances are only supported on structs")
      | [Tok.str _] => pure (wrong .valueAsType "expected a type, not a value")
      | [Tok.ident x] => do
        pure <| if ← namesStruct x then
          wrong .conformance "structs only conform to traits or trait compositions; remove the struct type from the conformance list" else none
      | ts => pure <| if ts.contains (.ident "else") then
          wrong .conformance "conformance messages are only supported on structs" else none
    return (p, error)
where
  /-- Whether `x` names a struct in the file being read. -/
  namesStruct (x : Name) : Walk Bool := do
    match ← attempt (lookupName linkFuel (← read).found x false []) with
    | .ok (some (.declared f y)) => pure <| (← getThe LinkState).read.any fun (r, _) => r.number == f && r.items.any (·.form == .declares .struct y)
    | .ok (some (.prelude y)) => pure (Check.preludeStructs.contains y || (NumTy.ofPrelude? y).isSome)
    | _ => pure false

/-- The head of the extension `e`. -/
def extensionHead (e : FoundExtension) : Walk (List Token) := do
  let line := e.item.line
  let mark := (← get).mark
  let at_ (ts : List Tok) : List Token := ts.map (⟨·, line⟩)
  let name := headName mark e.number e.file.number
  let file := e.file.found.file
  let wrongTarget : LinkError := ⟨file, e.item.line, .unknownName, s!"can't find a struct named '{e.written}'"⟩
  let isStruct ← match e.target with
    | .ok (some (.declared f x)) => do
      let read := (← getThe LinkState).read.find? (·.1.number == f)
      pure (read.any fun (r, _) => r.items.any (·.form == .declares .struct x))
    | .ok (some (.prelude x)) | .ok (some (.library x)) => pure ((Check.preludeStructs ++ Check.importedStructs).contains x || (libraryParams.lookup x).isSome)
    | _ => pure false
  let target := match e.target with
    | .ok (some (.declared f x)) => joinedName mark f x
    | _ => e.written
  let errors := if isStruct then bodyErrors e else [match e.target with
    | .error why => why
    | .ok _ => wrongTarget]
  let listed ← if isStruct then listedTraits e else pure []
  let wrong := listed.filterMap (·.2)
  let errors := errors.filter (·.kind == .syntax) ++ wrong ++ errors.filter (·.kind != .syntax)
  let traits ← renameUses [] (((listed.filter (·.2.isNone)).map (·.1)).intersperse (at_ [.sym ","])).flatten
  let uses ← errors.mapM fun why => do pure (useOf why.line (← reportName why) ++ [⟨.newline, why.line⟩])
  let given := listedNames (← givenTraits e).flatten
  let constants := (e.parts.members.filterMap memberKind).filterMap fun (x, method) =>
    if method && !Check.methodOnlyOperator x then none else some x
  let bounds := traits.map fun t => if t.tok == .sym "," then { t with tok := .sym "&" } else t
  let bounds := if bounds.getLast?.any (·.tok == .sym "&") then bounds.dropLast else bounds
  let brackets := if bounds.isEmpty then [] else at_ [.sym "[", .ident "T", .sym ":"] ++ bounds ++ at_ [.sym "]"]
  return hiddenDecorator line extendsDecorator [.int e.number, .str (" ".intercalate (target :: given)), .str "", .str "",
      .str (" ".intercalate constants)] ++
    at_ [.ident "def", .ident name] ++ brackets ++ at_ [.sym "(", .sym ")", .sym ":", .newline, .indent 4] ++
    (if uses.isEmpty then at_ [.ident "pass", .newline] else uses.flatten) ++ at_ [.dedent]

/-- The head `ts` of the extension `e`, as `extensionHead` gives it, with who sees it, `seen`, and with
those of its traits that it does not give: the extension must stand in the file of the struct or of the
trait, or in one that one of these imports with a star. Nobody sees one that is lost. -/
def withSight (mark : String) (s : LinkState) (e : FoundExtension) (seen : List String) (ts : List Token) : List Token :=
  let near (f : Nat) := (s.starred linkFuel [] [f]).contains e.file.number
  let listed := match ts[5]?.map (·.tok) with
    | some (Tok.str t) => (t.splitOn " ").drop 1
    | _ => []
  let ofFile (x : Name) := (x.splitOn mark).length > 1
  let orphans := listed.filter fun x =>
    !(e.structAt.any (near ·.1) || ofFile x && near (fileOfName mark x))
  let nearFiles := if listed.isEmpty || e.structAt.any (near ·.1) then [] else
    (s.read.filter fun (r, _) => near r.number).map fun (r, _) => s!"#{r.number}"
  let seen := if e.isLost then [] else seen
  ts.zipIdx.map fun (t, i) =>
    if i == 7 then { t with tok := .str (" ".intercalate seen) } else
    if i == 9 then { t with tok := .str (" ".intercalate (orphans ++ nearFiles)) } else t

/-- The struct whose tokens are `ts`, with the members `members` after its own. -/
def withExtensions (ts : List Token) (members : List Token) : List Token :=
  if members.isEmpty then ts else
  let line := (ts.head?.map (·.line)).getD 0
  let (decorators, own) := ts.splitAt (ts.length - (afterDecorators ts.length ts).length)
  let (head, body) := splitOutside (· == .sym ":") 0 [] own
  decorators ++ head ++ body.take 1 ++ match ts.getLast?.map (·.tok) with
    | some Tok.dedent => (body.drop 1).dropLast ++ members ++ body.drop (body.length - 1)
    | _ => [⟨.newline, line⟩, ⟨.indent 4, line⟩] ++ body.drop 1 ++ members ++ [⟨.dedent, line⟩]

/-- The extensions `es` of a file in the order in which the turn of the first one checks them: this
one, the others of its struct, and the rest. -/
def turnsOf : List FoundExtension → List FoundExtension
  | [] => []
  | e :: es =>
    let (same, rest) := es.partition fun d => d.structAt.isSome && d.structAt == e.structAt
    e :: same ++ rest

end MojoGrimoire.Parse
