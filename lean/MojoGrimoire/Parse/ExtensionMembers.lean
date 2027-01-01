import MojoGrimoire.Parse.Extensions

/-!
The members that extensions give the structs of a joined program (#2503).

A struct has the members of all its extensions that the program needs. Where a use sees only some of
them (`MemberView`), the struct has those once more under the name of that use, so that whatever
looks a member up finds just what the use sees.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- A member of an extension: its name, whether it is a method, its tokens as written, and once the
program needs it, as it stands there. -/
structure ExtensionMember where
  extension : FoundExtension
  name : Name
  method : Bool
  written : List Token
  joined : Option (List Token) := none

/-- The members of the extension `e` that no error in its body is about. -/
def FoundExtension.membersOf (e : FoundExtension) : List ExtensionMember :=
  (takenMembers e).filterMap fun m => (memberKind m).map fun (name, method) => { extension := e, name, method, written := m }

/-- The view whose name `x` is, with the mark `mark`, by its number. -/
def viewNumber? (mark : String) (x : Name) : Option Nat :=
  match x.splitOn (mark ++ "v") with
  | [_, i] => i.toNat?
  | _ => none

/-- The numbers of the views that the tokens `ts` use. -/
def viewsIn (mark : String) (ts : List Token) : List Nat :=
  ts.filterMap fun t => match t.tok with
    | .ident x => viewNumber? mark x
    | _ => none

/-- A member of a struct in the joined program: its name, whether it is a method, the number of its
extension, if one gives it, whether no use finds it (`FoundExtension.isLost`), and its tokens. -/
structure StructMember where
  name : Name
  method : Bool
  extension : Option Nat
  lost : Bool := false
  tokens : List Token

/-- The members with a name of the struct whose tokens in the joined program are `ts`. -/
def ownMembers (ts : List Token) : List StructMember :=
  let own := afterDecorators ts.length ts
  let body := (splitOutside (· == .sym ":") 0 [] own).2.drop 1
  let body := if body.head?.any (·.tok == .newline) then (body.drop 2).dropLast else body
  (joinDecorators (fileScopePieces 0 [] body)).filterMap fun m =>
    (memberKind m).map fun (name, method) => { name, method, extension := none, tokens := m }

/-- The members among `ms` that a use which sees `v` finds under its name: the methods, or the first
one if that is a constant. -/
def MemberView.finds (v : MemberView) (ms : List StructMember) : List StructMember :=
  let named := ms.filter fun m => m.name == v.name && (!m.lost || !v.own)
  let found := (if v.own then named.filter (·.extension.isNone) else []) ++
    v.extensions.flatMap fun e => named.filter (·.extension == some e)
  match found with
  | m :: _ => if m.method then found.filter (·.method) else [m]
  | [] => []

/-- The member `m` under the name `x`. -/
def StructMember.under (x : Name) (m : StructMember) : List Token :=
  let decorators := m.tokens.take (m.tokens.length - (afterDecorators m.tokens.length m.tokens).length)
  decorators ++ renameDeclared (fun _ => x) (afterDecorators m.tokens.length m.tokens)

/-- The members of each struct that extensions extend, all of them, by its file and its name. -/
abbrev ExtendedStructs := List ((Nat × Name) × List StructMember)

/-- Whether a use that sees `v` finds in the struct with the members `ms` just what has the name
there: then it needs no name of its own. -/
def MemberView.isWhole (v : MemberView) (ms : List StructMember) : Bool :=
  let named := ms.filter (·.name == v.name)
  named.length == (v.finds ms).length && !named.any (·.lost) && (named.all (·.method) || named.length ≤ 1)

/-- The numbers of the views `vs` that need a name of their own among `structs`: those that find in some
struct less than what has the name there. -/
def partialViews (vs : Array MemberView) (structs : ExtendedStructs) : List Nat :=
  (List.range vs.size).filter fun i => match vs[i]? with
    | some v => structs.any fun (_, ms) =>
      ms.any (fun m => m.name == v.name && m.extension.any fun e => v.own || v.extensions.contains e) && !v.isWhole ms
    | none => false

/-- What stands in the joined program for the members of extensions in the struct with the members
`ms`: each under its own name, but a second one of a name of which one is a constant under a name
that nothing uses, since it is no error; and then those that the views `views` find, each with its
name. The mark of the program is `mark`. -/
def extensionTokens (mark : String) (ms : List StructMember) (views : List (Name × MemberView)) : List Token :=
  let own := ms.zipIdx.flatMap fun (m, k) => match m.extension with
    | none => []
    | some e =>
      let hidden := m.lost || (ms.take k).any fun o => o.extension != some e && o.name == m.name && !(o.method && m.method)
      -- A struct keeps its destructor apart from its methods, and that of an extension is none.
      if hidden then m.under s!"{m.name}{mark}x{e}" else if m.name == "__deinit__" || m.name == "__del__" then m.under "__deinit__extension" else m.tokens
  own ++ views.flatMap fun (x, v) => (v.finds ms).flatMap (·.under x)

/-- The tokens `ts` where a use has the name of its member unless `views` has its view. -/
def withoutViews (mark : String) (names : Array MemberView) (views : List Nat) (ts : List Token) : List Token :=
  if names.isEmpty then ts else ts.map fun t => match t.tok with
    | .ident x => match viewNumber? mark x with
      | some i => if views.contains i then t else match names[i]? with
        | some v => { t with tok := .ident v.written }
        | none => t
      | none => t
    | _ => t

end MojoGrimoire.Parse
