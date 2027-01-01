import MojoGrimoire.Parse.PointerSyntax

/-!
The structs of a file that have origin parameters (#1822), found in its tokens before it is
parsed, since a type may name one before its declaration.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The tokens `toks` up to the `]` that ends them, parted at the commas outside
other brackets, where `part` is the part so far, the last token first, and
`depth` the number of open brackets in it. -/
def bracketParts (part : List Tok) (depth : Nat) : List Tok → Option (List (List Tok))
  | [] => none
  | t :: ts =>
    if depth == 0 && t == .sym "]" then some [part.reverse]
    else if depth == 0 && t == .sym "," then (bracketParts [] 0 ts).map (part.reverse :: ·)
    else bracketParts (t :: part) (if [.sym "[", .sym "("].contains t then depth + 1
      else if [.sym "]", .sym ")"].contains t then depth - 1 else depth) ts

/-- The parameters of a struct whose brackets hold the parts `parts`, each with
what a pointer with it may do when it is an origin. The parameter `m` of
`[m: Bool, //, o: Origin[mut=m]]` goes with its origin. -/
def heldSlots (parts : List (List Tok)) : List HeldSlot :=
  let muts := parts.filterMap fun
    | [.ident _, .sym ":", .ident "Origin", .sym "[", .ident "mut", .sym "=", .ident m, .sym "]"] => some m
    | _ => none
  let step (slots : List HeldSlot) (part : List Tok) : List HeldSlot :=
    let place := if slots.any (·.name == "*") then CtKind.keyword else .either
    match part with
    | [.sym "//"] => slots.map fun p => { p with place := .inferred }
    | [.sym "*"] => slots ++ [⟨"*", none, .keyword⟩]
    | [.ident o, .sym ":", .ident "Origin", .sym "[", .ident "mut", .sym "=", .ident m, .sym "]"] =>
      let kind := if m == "True" then .changing else if m == "False" then .reading else .same [openRoot ("Self." ++ o)]
      slots ++ [⟨o, some kind, place⟩]
    | [.ident x, .sym ":", .ident b] =>
      if b == "Bool" && muts.contains x then slots else slots ++ [⟨x, originBound? ("Self." ++ x) [b], place⟩]
    | .sym "*" :: .ident x :: _ => slots ++ [⟨x, none, .variadic⟩]
    | .ident x :: _ => slots ++ [⟨x, none, place⟩]
    | _ => slots
  (parts.foldl step []).filter (·.name != "*")

/-- The structs that the tokens `toks` declare with origin parameters,
`struct V[T: Copyable, o: Origin]`, with all their parameters. A type may name
one before its declaration. -/
def heldStructsOf : List Tok → List (Name × List HeldSlot)
  | .ident "struct" :: .ident s :: .sym "[" :: rest =>
    let slots := ((bracketParts [] 0 rest).map heldSlots).getD []
    (if slots.any (·.kind.isSome) then [(s, slots)] else []) ++ heldStructsOf rest
  | _ :: rest => heldStructsOf rest
  | [] => []

/-- The structs with origin parameters that the file with the tokens `toks` can name: its own, and
`BorrowedFileDescriptor` of the library (#2509), unless it declares a struct by that name. -/
def heldStructsIn (toks : List Tok) : List (Name × List HeldSlot) :=
  let view := "BorrowedFileDescriptor"
  if (toks.zip (toks.drop 1)).any (· == (.ident "struct", .ident view)) then heldStructsOf toks
  else heldStructsOf toks ++ [(view, [⟨"origin", some .reading, .either⟩])]

end MojoGrimoire.Parse
