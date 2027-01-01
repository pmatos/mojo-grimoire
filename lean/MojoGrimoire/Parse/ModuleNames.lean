import Std.Data.HashMap
import MojoGrimoire.Check.PreludeNames
import MojoGrimoire.Parse.ModuleFiles
import MojoGrimoire.Parse.ModuleItems
import MojoGrimoire.Parse.LibraryFiles
import MojoGrimoire.Parse.LibraryNames

/-!
What a name of a file refers to, in a program of several files (#1817).

The names of a file are those it declares, those it imports by name, those
of its star imports, and then the prelude's, since every file starts with an
unseen `from std.prelude import *`. All of them can be reached from outside,
as `a.n` or with `from a import n`: a file passes on what it imports.

- Star imports are looked at only for a name that the file neither declares
  nor imports, the last one first. A name with a leading `_` does not come
  through one.
- `import p.m` binds `p`, through which `p.m` can be reached too. `p.m` is
  otherwise not a member of `p`. With `as x` it binds `x` alone, the module
  `p.m`.
- `from p import n` takes the name `n` of the package `p`, and otherwise its
  module `n`.
- Two `from` imports of one name must give the same declaration.

A file is read when a name is first looked up in it, or on the way to a
module inside it. Reading it reports, in the order of the text, a line that
cannot stand at file scope, a name declared twice other than two functions,
and an unknown module in an `import`. Then the files of its star imports are
read, the last one first. What a `from` import names is looked up only when
something needs it.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- What a name refers to: a declaration of a file, by the file's number; a
module, with the paths of the modules inside it that an `import` made
reachable through it; a name of the prelude; a name of the library that
the prelude lacks; or one that the model lacks too. -/
inductive Entity where
  | declared (file : Nat) (name : Name)
  | module (path : List Name) (reachable : List (List Name))
  | prelude (name : Name)
  | library (name : Name)
  | unread (name : Name)
  deriving DecidableEq, Repr

/-- What is wrong with a program of several files: an error of a class of
its own, `invalidImport`, a name declared twice, an extension of what is no struct, a name that needs itself, a
module called, a `raise` outside every function, a decorator that an import cannot have, a syntax error, or a construct
that the model lacks. -/
inductive LinkErrorKind where
  | invalidImport
  | duplicate
  | unknownName
  | recursive
  | moduleCall
  | raisingCall
  | invalidDecorator
  | conformance
  | valueAsType
  | syntax
  | outside
  deriving DecidableEq, Repr

/-- An error of a program of several files: the file and the line where it
stands, its kind, and what went wrong. -/
structure LinkError where
  file : List Name
  line : Nat
  kind : LinkErrorKind
  message : String
  deriving DecidableEq, Repr

/-- Why a lookup stops: an error, or the import of a name that leads back to
itself, with whether a star import does. -/
inductive Stop where
  | error (e : LinkError)
  | cycle (e : LinkError) (star : Bool)

/-- The error that a stopped lookup reports. -/
def Stop.toError : Stop → LinkError
  | .error e | .cycle e _ => e

/-- A file that has been read: its number, in the order of reading, the
module it is, its items, and what comes before the lines of its text in the
program that joins the files. -/
structure ReadModule where
  number : Nat
  found : FoundModule
  items : List Item
  offset : Nat

/-- What the lookup knows so far: the files read, last first, each with the
error of reading it, if any; the lines they hold; and each `from` import
followed, by its file, line and name: under way, or its result. For the extensions that each file
sees (#2503), the files of its star imports, last one first, what its `from` imports have added in
the order in which their names were resolved, and the extensions whose heads were looked at. -/
structure LinkState where
  read : List (ReadModule × Option LinkError) := []
  lines : Nat := 0
  followed : Std.HashMap (Nat × Nat × Name) (Option (Except LinkError (Entity × Bool))) := {}
  stars : List (Nat × Nat) := []
  added : List (Nat × Nat) := []
  headed : List Nat := []

/-- The number in the program of the extension `k` of the file number `f`. -/
def extensionNumber (f k : Nat) : Nat := f * 1000 + k

/-- The numbers of the extensions that stand in the file `r`. -/
def ReadModule.extensions (r : ReadModule) : List Nat :=
  (List.range (r.items.countP fun i => i.form matches .extends _)).map (extensionNumber r.number)

/-- The files `fs`, each with those of its star imports after it. -/
def LinkState.starred (s : LinkState) : Nat → List Nat → List Nat → List Nat
  | 0, seen, _ | _, seen, [] => seen
  | fuel + 1, seen, f :: fs =>
    if seen.contains f then s.starred fuel seen fs else
      s.starred fuel (seen ++ [f]) (((s.stars.filter (·.1 == f)).map (·.2)) ++ fs)

/-- The extensions that the file number `f` sees: its own, those of its star imports, the last one
first, and what `from` imports have added to one of these files, in the order of their
names. -/
def LinkState.sees (s : LinkState) (f : Nat) : List Nat :=
  if s.read.all (·.1.extensions.isEmpty) then [] else
  let files := s.starred 10000 [] [f]
  let own := files.flatMap fun g => ((s.read.find? (·.1.number == g)).map (·.1.extensions)).getD []
  (own ++ (s.added.filter (files.contains ·.1)).map (·.2)).eraseDups

/-- The file number `f` with what the module `found` sees added to its list, as a `from` import
copies it. -/
def LinkState.adding (s : LinkState) (f : Nat) (found : FoundModule) : LinkState :=
  match s.read.find? (·.1.found.file == found.file) with
  | some (r, _) =>
    let new := (s.sees r.number).filter fun e => !s.added.contains (f, e)
    { s with added := s.added ++ new.map (f, ·) }
  | none => s

/-- The monad of the lookup, whose state outlives an error. -/
abbrev Link := ReaderT ModuleFiles (ExceptT Stop (StateM LinkState))

/-- How deep imports may lead. -/
def linkFuel : Nat := 10000

/-- Fails with an error at a line of a file. -/
def linkFail {α : Type} (file : List Name) (line : Nat) (message : String)
    (kind : LinkErrorKind := .invalidImport) : Link α :=
  throw (.error ⟨file, line, kind, message⟩)

/-- Whether every file has the name `n` from the prelude: one of
`preludeNames`, or `List`, which that list leaves out because the parser reads
it as a type and not as a name. -/
def inPrelude (n : Name) : Bool := n == "List" || Check.preludeNames.contains n

/-- What the name `n` of the module of the library at `path` is, if it is known
to have one: a name of the prelude, unless the package has another declaration
of that name (`packageOwn`), one that the model has (`importable`), a module,
or one that the model lacks. -/
def libraryEntity (path : List Name) (n : Name) : Option Entity :=
  if path == ["std", "prelude"] && inPrelude n then some (.prelude n)
  else if path.take 2 == ["std", "complex"] && ((packageRow packageOwn path).getD []).contains n then some (.library complexAbs)
  else if ((importable.lookup (showPath path)).getD []).contains n then
    some (if inPrelude n then .prelude n else .library n)
  else if libraryHas path n != some true then none
  else if inPrelude n && n != "std" && !((packageRow packageOwn path).getD []).contains n then some (.prelude n)
  else if path == ["std", "os"] && n == "path" then some (.module (path ++ [n]) [])
  else some (.unread n)

/-- Whether the tables of the names of the library may lack the name `n`: a private one, or one
for Python or another device. -/
def mayBeUnlisted (n : Name) : Bool :=
  n.startsWith "_" || ["py", "gpu", "device", "mlir"].any fun w => (n.toLower.splitOn w).length > 1

/-- Fails for the name `n`, which the module of the library at `path` is not
known to have, used in `message`: with an error of the program when the names of
the module are listed (`packageNames`, `libraryFiles`), and otherwise outside the subset. -/
def lacksName {α : Type} (file : List Name) (line : Nat) (path : List Name) (n : Name) (message : String) :
    Link α :=
  if (libraryHas path n).isSome || (packageRow libraryFiles path).isSome && !mayBeUnlisted n then
    linkFail file line message
  else linkFail file line s!"the name `{n}` of `{showPath path}`" .outside

/-- What a name declared earlier in a file was declared by. -/
inductive Binder where
  | module (renamed : Bool)
  | name
  | item (kind : ItemKind)
  deriving DecidableEq

/-- Whether a name bound by `old` may be bound again by `new` in one scope:
two functions, two modules without an `as`, or a `from` import after one or
after a struct, which is ambiguous instead unless both are the same. -/
def Binder.mayRepeat : Binder → Binder → Bool
  | .item .function, .item .function | .module false, .module false
  | .name, .name | .item .struct, .name => true
  | _, _ => false

/-- The names that an item binds, each with what binds it. -/
def Item.binds (i : Item) : List (Name × Binder) :=
  match i.form with
  | .declares k x => [(x, .item k)]
  | .extends _ => []
  | .imports (.modules ms) => ms.map fun
    | (_, some x) => (x, .module true)
    | (m, none) => (m.parts.headD "", .module false)
  | .imports (.names _ ns) => ns.map fun (n, k) => (k.getD n, .name)
  | .imports (.star _) => []

mutual
/-- The module that `m` names in the file `file`, at the line `line`,
reading the packages on the way to it. -/
def locate (fuel : Nat) (file : List Name) (line : Nat) (m : ModulePath) : Link FoundModule :=
  match fuel with
  | 0 => linkFail file line "imports too deep" .outside
  | fuel + 1 => do
    let fs ← read
    let base ← match relativeBase fs file m.dots with
      | .ok b => pure b
      | .error e => linkFail file line e
    if m.dots == 0 && m.parts.head? == some "std" then
      for k in List.range m.parts.length do
        unless isLibraryModule (m.parts.take (k + 1)) do
          linkFail file line s!"unable to locate module '{m.parts.getD k ""}'"
      return ⟨m.parts, m.parts, "", true⟩
    if m.parts.isEmpty then
      let some r := fs.find base | linkFail file line s!"unable to locate module '{showPath base}'"
      return r
    let mut path := base
    let mut last : Option FoundModule := none
    for x in m.parts do
      if let some r := last then
        unless r.package do linkFail file line s!"unable to locate module '{x}'"
        let _ ← readModule fuel r
      path := path ++ [x]
      let some r := fs.find path | linkFail file line s!"unable to locate module '{x}'"
      let itself := m.dots == 0 && r.file == file && file.length == 1
      if itself || (m.dots == 0 && file == fs.main && path == file) then
        linkFail file line s!"module '{x}' cannot import itself"
      last := some r
    let some r := last | linkFail file line "expected module name"
    return r

/-- Reads the file of a module, unless it has been read. -/
def readModule (fuel : Nat) (found : FoundModule) : Link ReadModule :=
  match fuel with
  | 0 => linkFail found.file 0 "imports too deep" .outside
  | fuel + 1 => do
    if let some (r, e) := (← get).read.find? (·.1.found.file == found.file) then
      if let some e := e then throw (.error e)
      return r
    let s ← get
    let text := fileItems found.source
    let r : ReadModule := ⟨s.read.length, found, text.items, s.lines⟩
    set { s with read := (r, none) :: s.read, lines := s.lines + (found.source.splitOn "\n").length + 1 }
    try
      checkItems fuel r text
      for i in r.items.reverse do
        if let .imports (.star m) := i.form then
          let r' ← locate fuel found.file i.line m
          unless m.dots == 0 && m.parts.head? == some "std" do
            let read ← readModule fuel r'
            modify fun s => { s with stars := s.stars ++ [(r.number, read.number)] }
      return r
    catch stop =>
      let e := stop.toError
      modify fun s => { s with read := s.read.map fun (q, old) => (q, if q.number == r.number then some e else old) }
      throw (.error e)

/-- What reading the file `r` reports of its items: an unknown module in an
`import`, a name bound twice, and the error of its text. -/
def checkItems (fuel : Nat) (r : ReadModule) (text : FileItems) : Link Unit :=
  match fuel with
  | 0 => linkFail r.found.file 0 "imports too deep" .outside
  | fuel + 1 => do
    let file := r.found.file
    let broken (e : SyntaxError) : Link Unit := linkFail file e.line e.message
      (if e.message == raiseOutside then .raisingCall else if e.message == notRecursive then .invalidDecorator else .syntax)
    if let some e := text.error then if e.message == notRecursive then broken e
    let mut seen : Std.HashMap Name Binder := {}
    for i in r.items do
      if let some e := text.error then if e.line ≤ i.line then broken e
      if let .imports (.modules ms) := i.form then
        for (m, _) in ms do let _ ← locate fuel file i.line m
      for (x, b) in i.binds do
        if x == "std" && b != .module false then
          linkFail file i.line "invalid redefinition of 'std'" .duplicate
        if let some old := seen[x]? then
          unless old.mayRepeat b do linkFail file i.line s!"invalid redefinition of '{x}'" .duplicate
        else seen := seen.insert x b
    if let some e := text.error then broken e
end

/-- What the imports of one scope have given a name so far: the first thing,
with whether it is a module found inside a package that has no such name; and
the first module so found after a first thing that is none. -/
structure Imported where
  first : Option (Entity × Bool) := none
  inside : Option Entity := none

/-- What the name refers to: such a module goes before what was there. -/
def Imported.entity (i : Imported) : Option Entity := i.inside <|> i.first.map (·.1)

/-- The name with one more thing `e` that a `from` import gives it in the file
number `k`, which `inside` tells to be a module found inside a package; or
`none` when the name is ambiguous. Such a module never makes it so, and
changes nothing where the name is a struct of the file or already such a
module. -/
def Imported.add (i : Imported) (k : Nat) (e : Entity) (inside : Bool) : Option Imported :=
  match i.first with
  | none => some { first := some (e, inside) }
  | some (old, oldInside) =>
    let kept := oldInside || match old with
      | .declared f _ => f == k
      | _ => false
    if inside then some (if kept || i.inside.isSome then i else { i with inside := some e })
    else if oldInside || old != e then none else some i

/-- What the name `n` of the module `found` refers to, if it has one. With
`star`, the lookup comes through a star import. `seen` holds the files whose
star imports led here. -/
def lookupName (fuel : Nat) (found : FoundModule) (n : Name) (star : Bool) (seen : List (List Name × Bool)) :
    Link (Option Entity) :=
  match fuel with
  | 0 => linkFail found.file 0 "imports too deep" .outside
  | fuel + 1 => do
    if found.path.head? == some "std" && found.file == found.path then
      if star && n.startsWith "_" then return none
      let e := libraryEntity found.path n
      if star && e.isNone && inLibraryModule (showPath found.path) n then
        linkFail found.file 0 s!"an import of `{n}` from `{showPath found.path}`" .outside
      return e
    if seen.contains (found.file, star) then return none
    let r ← readModule fuel found
    if star && n.startsWith "_" then return none
    let file := found.file
    let mut reachable : Option (List (List Name)) := none
    let mut got : Imported := {}
    for i in r.items do
      match i.form with
      | .extends _ => pure ()
      | .declares _ x => if x == n then got := { first := some (.declared r.number n, false) }
      | .imports (.modules ms) =>
        for (m, k) in ms do
          if k.getD (m.parts.headD "") == n then
            if k.isSome then return some (.module (← locate fuel file i.line m).path [])
            reachable := some (reachable.getD [] ++ [m.parts.drop 1])
      | .imports (.names m ns) =>
        for (x, k) in ns do
          if k.getD x == n then
            let (e, inside) ← member fuel r i.line m x star
            match got.add r.number e inside with
            | some i => got := i
            | none => linkFail file i.line s!"import of '{n}' is ambiguous"
      | .imports (.star _) => pure ()
    if let some subs := reachable then return some (.module [n] (subs.filter (!·.isEmpty)))
    if let some e := got.entity then return some e
    for i in r.items.reverse do
      if let .imports (.star m) := i.form then
        let r' ← locate fuel file i.line m
        if let some e ← lookupName fuel r' n true ((file, star) :: seen) then return some e
    return if n == "std" then some (.module ["std"] []) else if inPrelude n then some (.prelude n) else none
where
  /-- What `n` is in a `from m import n` of the file `r`, and whether it is a
  module found inside a package that has no such name. -/
  member (fuel : Nat) (r : ReadModule) (line : Nat) (m : ModulePath) (n : Name) (star : Bool) :
      Link (Entity × Bool) := do
    let file := r.found.file
    let key := (r.number, line, n)
    match (← get).followed[key]? with
    | some (some (.ok e)) => return e
    | some (some (.error e)) => throw (.error e)
    | some none =>
      throw (.cycle ⟨file, line, .recursive, "attempt to resolve a recursive reference to declaration"⟩ star)
    | none => pure ()
    let keep (x : Option (Except LinkError (Entity × Bool))) : Link Unit :=
      modify fun s => { s with followed := s.followed.insert key x }
    keep none
    try
      let found ← locate fuel file line m
      let e ← try lookupName fuel found n false [] catch
        | .cycle e starred =>
          if found.package && (starred || file == found.file) then pure none else throw (.error e)
        | stop => throw stop
      let e ← match e with
        | some e => pure (e, false)
        | none => do
          let kind := if found.package then "package" else "module"
          let missing := s!"{kind} '{showPath found.path}' does not contain '{n}'"
          let library := m.dots == 0 && m.parts.head? == some "std"
          if library && isLibraryModule (found.path ++ [n]) then pure (.module (found.path ++ [n]) [], true) else
          if library then lacksName file line found.path n missing
          unless found.package do linkFail file line missing
          let some sub := (← read).find (found.path ++ [n]) | linkFail file line missing
          pure (.module sub.path [], true)
      keep (some (.ok e))
      modify (·.adding r.number found)
      return e
    catch stop =>
      match stop with
      | .error e => keep (some (.error e))
      | .cycle .. => modify fun s => { s with followed := s.followed.erase key }
      throw stop

end MojoGrimoire.Parse
