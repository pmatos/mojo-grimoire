import MojoGrimoire.Parse.ExtensionMembers

/-!
The declarations of the joined program with what the extensions give their structs (#2503).

A struct holds its own members, then those of its extensions that some use can see, and each
head tells which files see the extension. A function whose own imports let it see more says so itself.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- The state of the joining: that of the lookup and of the renaming, and
the declarations that the program holds, by file and name. -/
abbrev Join := StateT WalkState Link

/-- Runs the renaming `w` in the file `r`. -/
def inFile {α : Type} (r : ReadModule) (w : Walk α) : Join α := w.run r

/-- A declaration of the joined program: its tokens, and the file and the name of a struct, or the
extension whose head it is. -/
structure JoinedItem where
  tokens : List Token
  struct : Option (Nat × Name) := none
  head : Option Nat := none

/-- What the joining knows of extensions (#2503): those that the program has, the members that they
give, and the numbers of the views that its tokens use. -/
structure Extended where
  extensions : List FoundExtension := []
  members : List ExtensionMember := []
  views : Std.HashSet Nat := {}

/-- The state `x` after the tokens `ts` joined the program. -/
def Extended.using (x : Extended) (mark : String) (ts : List Token) : Extended :=
  { x with views := x.views.insertMany (viewsIn mark ts) }

/-- The lines of the joined text with an import in a function, each with the extensions that it lets the function
see. -/
def localSights : Join (List (Nat × List Nat)) := do
  let s ← getThe LinkState
  let mut out : List (Nat × List Nat) := []
  for (r, _) in s.read do
    for (f, e) in s.added do
      if localList r.number 0 ≤ f && f < localList (r.number + 1) 0 then
        out := (r.offset + (f - localList r.number 0), [e]) :: out
    for (n, line, m) in (← get).localStars do
      if n == r.number then
        if let some f ← inFile r (starModule? m line) then out := (r.offset + line, s.sees f) :: out
  return out

/-- The tokens `ts` of the program with a decorator (`seesDecorator`) for each function of a file, or method, in which one
of the lines of `sights` stands. -/
def withLocalSights (sights : List (Nat × List Nat)) (ts : List Token) : List Token := Id.run do
  if sights.isEmpty then return ts
  let mut out : Array Token := #[]
  let mut depth := 0
  let mut type := false
  let mut last : Option (Nat × Nat) := none
  let mut found : Std.HashMap Nat (Nat × List Nat) := {}
  for (t, i) in ts.zipIdx do
    match t.tok with
    | .indent _ => depth := depth + 1
    | .dedent => depth := depth - 1
    | .ident x =>
      if depth == 0 && (x == "struct" || x == "trait") then type := true
      if x == "def" && (depth == 0 || depth == 1 && type) then
        last := some (i, t.line)
        if depth == 0 then type := false
    | _ => pure ()
    if let some (at_, line) := last then
      for (l, es) in sights do
        if l == t.line then found := found.insert at_ (line, ((found.getD at_ (0, [])).2 ++ es).eraseDups)
  for (t, i) in ts.zipIdx do
    if let some (line, es) := found[i]? then
      out := out ++ (hiddenDecorator line seesDecorator (es.map fun e => .int e)).toArray
    out := out.push t
  return out.toList

/-- The head `ts` of the extension number `e` with the names in `named` that uses of its constants have, of its struct with
the members `ms`. -/
def withUsedConstants (e : Nat) (ms : List StructMember) (named : List (Name × MemberView)) (ts : List Token) : List Token :=
  let used := named.filter fun (_, v) => (v.finds ms).any fun m => m.extension == some e && !m.method
  if used.isEmpty then ts else ts.zipIdx.map fun (t, i) => match i, t.tok with
    | 11, .str cs => { t with tok := .str (" ".intercalate (cs :: used.map (usedConstant ·.1))) }
    | _, _ => t

/-- The declarations `is` with what the extensions `x` give their structs. -/
def joinExtensions (is : List JoinedItem) (x : Extended) : Join (List Token) := do
  let { mark, views, .. } ← get
  if x.extensions.isEmpty && views.isEmpty then return is.flatMap (·.tokens)
  let given (at_ : Nat × Name) : List StructMember := x.members.filterMap fun m => match m.joined with
    | some tokens => if m.extension.structAt == some at_ then some { name := m.name, method := m.method, extension := some m.extension.number, lost := m.extension.isLost, tokens } else none
    | none => none
  let structs : ExtendedStructs := is.filterMap fun i => i.struct.map fun at_ => (at_, ownMembers i.tokens ++ given at_)
  let kept := partialViews views structs
  let mut used := x.views
  let named : List (Name × MemberView) := (kept.filter used.contains).filterMap fun i => (views[i]?).map fun v => (memberViewName mark i v, v)
  let s ← getThe LinkState
  let seen := s.read.map fun (r, _) => (r, s.sees r.number)
  let mut out : Array Token := #[]
  for i in is do
    let ts := match i.struct, i.head.bind fun k => x.extensions.find? (·.number == k) with
      | some at_, _ => withExtensions i.tokens (extensionTokens mark ((structs.lookup at_).getD []) named)
      | none, some e =>
        let files := seen.filterMap fun (r, es) => (es.findIdx? (· == e.number)).map fun k => s!"{r.number}:{k}"
        let ms := (e.structAt.bind (structs.lookup ·)).getD []
        withUsedConstants e.number ms named (withSight mark s e files i.tokens)
      | none, none => i.tokens
    out := out ++ (withoutViews mark views kept ts).toArray
  return withLocalSights (← localSights) out.toList

end MojoGrimoire.Parse
