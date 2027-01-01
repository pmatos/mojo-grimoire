import MojoGrimoire.Parse.ModuleRename

/-!
The members of a struct that a program of several files needs (#1817).

Of a struct of another file, a program needs its fields, its initializers,
its destructor and the methods and constants that its traits require. Any other method or
constant it needs only when something uses it, so an error in one that
nothing uses is never reported. A docstring goes with its field or constant. A member counts as used when a declaration
that the program needs has a member of its name after a `.`, on any value.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- A member of a struct as its file writes it, with its name if it is a
method or a constant, and once the program needs it, as it stands in the
joined program. -/
structure HeldMember where
  name : Option Name
  written : List Token
  joined : Option (List Token) := none

/-- A declaration that the joined program holds: its tokens and its file; for the head of an
extension its number; and for a struct whose members it may lack its name, the block of its body, whether
it declares a trait, its members and the tokens after them. -/
structure Held where
  tokens : List Token
  file : ReadModule
  struct : Option Name := none
  head : Option Nat := none
  body : Block := {}
  conforms : Bool := false
  members : List HeldMember := []
  tail : List Token := []

/-- The name of the method or the constant that the tokens `ts` of a member
declare. -/
def memberNameOf (ts : List Token) : Option Name :=
  let toks : List Tok := (afterDecorators ts.length ts).map (·.tok)
  match toks with
  | .ident "def" :: .ident x :: _ | .ident "comptime" :: .ident x :: _ => some x
  | _ => none

/-- Whether a string literal alone on the line after the member `m` is its
docstring: a constant or a field, with no `;` at the end of its line. -/
def takesDocstring (m : List Token) : Bool :=
  let declares := match (afterDecorators m.length m).head?.map (·.tok) with
    | some (.ident x) => x == "comptime" || x == "var"
    | _ => false
  declares && (m.dropLast.getLast?.map (·.tok)) != some (.sym ";")

/-- The member `m` of a struct and those after it, with the docstring of each
constant and field joined to it, so that the program holds the two together
or neither. `open_` says whether a docstring of `m` may follow. A `pass`
stands before any other string literal alone on its line, which is an error
whichever members the program holds. -/
def joinDocstrings (open_ : Bool) (m : List Token) : List (List Token) → List (List Token)
  | [] => [m]
  | p :: ps =>
    match p with
    | [⟨.str _, line⟩, ⟨.newline, _⟩] =>
      if open_ then joinDocstrings false (m ++ p) ps
      else m :: [⟨.ident "pass", line⟩, ⟨.newline, line⟩] :: joinDocstrings false p ps
    | _ => m :: joinDocstrings (takesDocstring p) p ps

/-- The item `i`, a declaration of another file, as the joined program holds
it: a struct with none of its members yet. -/
def holdItem (i : Item) : Walk Held := do
  let r ← read
  let body := afterDecorators i.tokens.length i.tokens
  let isIndent (t : Token) := match t.tok with
    | .indent _ => true
    | _ => false
  let (header, block) := body.span (!isIndent ·)
  let form := match i.form with
    | .declares k _ => k
    | _ => .function
  match form == .struct, block, block.reverse with
  | true, opening :: _, closing :: _ =>
    let decorators := i.tokens.take (i.tokens.length - body.length)
    let (head, under) ← renameLines (some (joinedName (← get).mark r.number)) [] header
    let members := match joinDecorators (fileScopePieces 0 [] (block.drop 1).dropLast) with
      | [] => []
      | m :: ms => joinDocstrings (takesDocstring m) m ms
    return {
      tokens := decorators ++ head ++ [opening], file := r, body := under
      struct := match i.form with | .declares _ x => some x | _ => none
      conforms := header.any (·.tok == .sym "(")
      members := members.map fun ts => { name := memberNameOf ts, written := ts }
      tail := [closing] }
  | _, _, _ => return { tokens := ← renameItem i, file := r, struct := match i.form with | .declares .struct x => some x | _ => none }

/-- The operators that call each comparison of a struct. -/
def comparisonSymbols : List (Name × List Name) :=
  [("__eq__", ["==", "!=", "in"]), ("__ne__", ["!="]), ("__lt__", ["<", ">"]), ("__gt__", [">", "<"]),
   ("__le__", ["<=", ">="]), ("__ge__", [">=", "<="])]

/-- The members that the tokens `ts` use: each name after a `.`, and the
operators of `comparisonSymbols`. -/
def usedMembers : List Token → List Name
  | ⟨.sym ".", _⟩ :: ⟨.ident x, l⟩ :: ts => writtenMethod x :: usedMembers (⟨.ident x, l⟩ :: ts)
  | ⟨.sym s, _⟩ :: ts => if ["==", "!=", "<", ">", "<=", ">="].contains s then s :: usedMembers ts else usedMembers ts
  | ⟨.ident "in", _⟩ :: ts => "in" :: usedMembers ts
  | _ :: ts => usedMembers ts
  | [] => []

/-- Whether the program needs the member `m` of a struct, given what it
uses, `used`, and the members that traits require, `required`. -/
def needsMember (used : Name → Bool) (required : List Name) (conforms : Bool) (m : HeldMember) : Bool :=
  match m.name with
  | none => true
  | some x =>
    used x || (conforms && required.contains x) ||
      if x.startsWith "__" && x.endsWith "__" then
        conforms || (comparisonSymbols.lookup x).all (·.any used)
      else false

/-- The methods that the traits of the library require and that no operator
calls. -/
def libraryRequired : List Name := ["write_to", "write_repr_to", "copy", "hash"]

/-- The methods and the constants that the traits among the items `is`
declare. -/
def requiredMembers (is : List Item) : List Name :=
  is.flatMap fun i => match i.form with
    | .declares .trait _ => (i.tokens.zip (i.tokens.drop 1)).filterMap fun (a, b) =>
      match a.tok, b.tok with
      | .ident "def", .ident x | .ident "comptime", .ident x => some x
      | _, _ => none
    | _ => []

/-- The tokens of the declaration `h` with the members that the program
needs. A struct that is left with none holds `pass`. -/
def Held.all (h : Held) : List Token :=
  let members := h.members.filterMap (·.joined)
  let line := (h.tokens.getLast?.map (·.line)).getD 0
  let members := if members.isEmpty && !h.tail.isEmpty then [[⟨.ident "pass", line⟩, ⟨.newline, line⟩]] else members
  h.tokens ++ members.flatten ++ h.tail

end MojoGrimoire.Parse
