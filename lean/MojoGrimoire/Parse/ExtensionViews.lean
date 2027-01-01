import MojoGrimoire.Parse.ModuleScopes

/-!
Which extensions a use of a member sees, in a program of several files (#2503).

Each file has a list of extensions (`LinkState.sees`), which grows while names are resolved, so that
two uses of one member in one body may see different ones. A use becomes one of a name of
its own for what it sees (`memberViewName`), and the struct gets under that name just the members that are
seen. Most programs need no such name: where a use sees all there is, it keeps the member's own.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- The name in the joined program for a use of the view number `i`. -/
def memberViewName (mark : String) (i : Nat) (v : MemberView) : Name := s!"{v.name}{mark}v{i}"

/-- The name of a use that sees `v`. -/
def useView (v : MemberView) : Walk Name := do
  let s ← get
  match s.views.findIdx? (· == v) with
  | some i => return memberViewName s.mark i v
  | none =>
    set { s with views := s.views.push v }
    return memberViewName s.mark s.views.size v

/-- The module that a star import in a function takes its names from, once it is read. -/
def starModule? (m : ModulePath) (line : Nat) : Walk (Option Nat) := do
  let r ← read
  let read : Link ReadModule := do readModule linkFuel (← locate linkFuel r.found.file line m)
  match ← attempt read with
  | .ok r => return some r.number
  | .error _ => return none

/-- The extensions that a use in the blocks `bs` of the file being read sees: those that imports in
the function give, and then those of the file. -/
def seenExtensions (bs : List Block) : Walk (List Nat) := do
  let r ← read
  let mut out : List Nat := []
  for b in bs do
    for (_, x) in b.names do
      if let .name _ _ line := x then
        out := out ++ ((← getThe LinkState).added.filter (·.1 == localList r.number line)).map (·.2)
    for (m, line) in b.stars do
      if let some f ← starModule? m line then out := out ++ (← getThe LinkState).sees f
  return (out ++ (← getThe LinkState).sees r.number).eraseDups

/-- Looks at the heads of the extensions `es`: the name of the struct is a use in its file, which adds
to the list of that file for the next use. -/
def lookAtHeads (es : List Nat) : Walk Unit := do
  for e in es do
    let s ← getThe LinkState
    if s.headed.contains e then continue
    modifyThe LinkState fun s => { s with headed := e :: s.headed }
    let some (r, _) := s.read.find? (·.1.extensions.contains e) | continue
    let targets := r.items.filterMap fun i => match i.form with
      | .extends x => some x
      | _ => none
    if let some x := targets[e - extensionNumber r.number 0]? then
      let _ ← attempt (lookupName linkFuel r.found x false [])

/-- Looks at the heads of the extensions of the struct named `s` that a use in the blocks `bs` sees, since it looks up
a member of that struct. -/
def lookAtStruct (bs : List Block) (s : Name) : Walk Unit := do
  let link ← getThe LinkState
  let named (e : Nat) : Bool := link.read.any fun (r, _) => r.extensions.contains e &&
    ((r.items.filterMap fun i => match i.form with
      | .extends x => some x
      | _ => none)[e - extensionNumber r.number 0]?) == some s
  lookAtHeads ((← seenExtensions bs).filter named)

/-- Resolves the names that are checked when the declaration `i` of the file `r` is used: those of the signature of a
function, of the traits of a struct and of the value of a constant. What they add to the file is there for the
next use. -/
def resolveSignature (r : ReadModule) (i : Item) : Walk Unit := do
  let ts := afterDecorators i.tokens.length i.tokens
  let ts := match i.form with
    | .declares .constant _ => ts.drop 1
    | _ => (splitOutside (· == Tok.sym ":") 0 [] (ts.drop 2)).1
  let mut prev : Option Tok := none
  for t in ts do
    if let .ident x := t.tok then
      unless prev == some (Tok.sym ".") || expressionWords.contains x || inPrelude x do
        let _ ← attempt (lookupName linkFuel r.found x false [])
    prev := some t.tok

/-- Resolves the signature of the declaration `x` of the file number `f` when the file being read first uses it through
a star import. -/
def useStarred (f : Nat) (x : Name) : Walk Unit := do
  let r ← read
  let s ← get
  if s.extended.isEmpty || f == r.number || s.signed.contains (f, x) then return
  if r.items.any fun i => match i.form with
      | .imports (.names _ ns) => ns.any fun (n, k) => k.getD n == x
      | _ => false then return
  modify fun s => { s with signed := (f, x) :: s.signed }
  let some (file, _) := (← getThe LinkState).read.find? (·.1.number == f) | return
  for i in file.items do
    if let .declares _ y := i.form then if y == x then resolveSignature file i

/-- The name of a use of the member `x` in the blocks `bs`, where an extension may give it. The rest of the
tokens is `after`. -/
def seenMember (bs : List Block) (x : Name) (after : List Token) : Walk Name := do
  let written ← shownMethod bs x after
  let seen ← seenExtensions bs
  lookAtHeads seen
  useView { name := x, extensions := seen, written }

end MojoGrimoire.Parse
