import MojoGrimoire.Parse.ExtensionMembers

/-!
The declarations of the joined program with what the extensions give their structs (#2503).

A struct holds its own members, then those of its extensions that some use can see, and each
head tells who sees the extension.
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

/-- The functions of the file `r` whose own imports let them see the extension number `e`. -/
def functionsSeeing (mark : String) (s : LinkState) (r : ReadModule) (e : Nat) : List Name :=
  let lines := (s.added.filter (·.2 == e)).filterMap fun (f, _) =>
    if localList r.number 0 ≤ f && f < localList (r.number + 1) 0 then some (f - localList r.number 0) else none
  if lines.isEmpty then [] else r.items.filterMap fun i => match i.form with
    | .declares _ x => if lines.any fun l => i.tokens.any (·.line == l) then some (joinedName mark r.number x) else none
    | _ => none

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
        let files := (seen.filter (·.2.contains e.number)).map (toString ·.1.number)
        withSight mark s e (files ++ seen.flatMap fun (r, _) => functionsSeeing mark s r e.number) i.tokens
      | none, none => i.tokens
    out := out ++ (withoutViews mark views kept ts).toArray
  return out.toList

end MojoGrimoire.Parse
