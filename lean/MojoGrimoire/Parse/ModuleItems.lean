import MojoGrimoire.Parse.FileScope
import MojoGrimoire.Parse.ImportForms

/-!
The declarations of a file, before they are read (#1817).

Of a file that it reads, a program needs only some declarations, and an
error inside another is never reported. So a file is first cut into its
imports and its declarations, of which only the names are known.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- What declares a name at file scope. Only functions may share one. -/
inductive ItemKind where
  | function
  | struct
  | trait
  | constant
  deriving DecidableEq, Repr

/-- What an item of a file is: an import, a declaration of a name, or an extension of the
struct that a name means (#2503). -/
inductive ItemForm where
  | imports (form : ImportForm)
  | declares (kind : ItemKind) (name : Name)
  | extends (target : Name)
  deriving DecidableEq, Repr

/-- An item at file scope: its form, its first line and its tokens, those of
its decorators and of its block included. -/
structure Item where
  form : ItemForm
  line : Nat
  tokens : List Token
  deriving Repr

/-- Cuts the tokens of a file after each logical line at file scope and the
block that follows it. `depth` counts the blocks that are open, and `cur`
holds the tokens of the piece being read, last first. -/
def fileScopePieces (depth : Nat) (cur : List Token) : List Token → List (List Token)
  | [] => if cur.isEmpty then [] else [cur.reverse]
  | t :: ts =>
    match t.tok with
    | .indent _ => fileScopePieces (depth + 1) (t :: cur) ts
    | .dedent =>
      if depth ≤ 1 then (t :: cur).reverse :: fileScopePieces 0 [] ts
      else fileScopePieces (depth - 1) (t :: cur) ts
    | .newline =>
      let opens := match ts.head?.map (·.tok) with
        | some (.indent _) => true
        | _ => false
      if depth == 0 && !opens then
        if cur.isEmpty then fileScopePieces 0 [] ts
        else (t :: cur).reverse :: fileScopePieces 0 [] ts
      else fileScopePieces depth (t :: cur) ts
    | _ => fileScopePieces depth (t :: cur) ts

/-- Joins each decorator to the declaration that follows it. -/
def joinDecorators : List (List Token) → List (List Token)
  | [] => []
  | p :: ps =>
    match joinDecorators ps with
    | q :: qs => if p.head?.map (·.tok) == some (.sym "@") then (p ++ q) :: qs else p :: q :: qs
    | [] => [p]

/-- The tokens of a declaration after its decorators. -/
def afterDecorators : Nat → List Token → List Token
  | 0, ts => ts
  | n + 1, ts =>
    if ts.head?.map (·.tok) == some (.sym "@") then
      afterDecorators n ((ts.dropWhile (·.tok != .newline)).drop 1)
    else ts

/-- The items of the tokens `piece`: one, or several imports with `;`
between them, or none for a line that declares nothing, such as the
docstring of the file. -/
def itemsOf (piece : List Token) : Except SyntaxError (List Item) := do
  let some first := piece.head? | return []
  let item (form : ItemForm) : List Item := [⟨form, first.line, piece⟩]
  let toks : List Tok := (afterDecorators piece.length piece).map (·.tok)
  match toks with
  | .ident "import" :: _ | .ident "from" :: _ =>
    ((piece.splitOnP (·.tok == .sym ";")).filter fun p => p.any (·.tok != .newline)).mapM fun p =>
      return ⟨.imports (← readImport p), first.line, p⟩
  | .ident "def" :: .ident x :: _ | .ident "fn" :: .ident x :: _
  | .ident "async" :: .ident "def" :: .ident x :: _ => return item (.declares .function x)
  | .ident "struct" :: .ident x :: _ | .ident "enum" :: .ident x :: _ | .ident "union" :: .ident x :: _
  | .ident "__enum" :: .ident x :: _ => return item (.declares .struct x)
  | .ident "__extension" :: .ident x :: _ => return item (.extends x)
  | .ident "trait" :: .ident x :: _ => return item (.declares .trait x)
  | .ident "comptime" :: .ident x :: _ => return item (.declares .constant x)
  -- A pattern stands under its first name.
  | .ident "comptime" :: .sym "(" :: rest =>
    match rest.find? (· != .sym "(") with
    | some (.ident x) => return item (.declares .constant x)
    | _ => throw ⟨first.line, "expected a name"⟩
  | .ident "comptime" :: _ => throw ⟨first.line, "expected a name"⟩
  | _ => return []

/-- The names of the methods and the constants that the extension `i` declares, each once. -/
def Item.extensionMembers (i : Item) : List Name :=
  if i.form matches .extends _ then (go 0 i.tokens).eraseDups else []
where
  /-- Those among tokens inside `depth` blocks. A declaration in a function is none. -/
  go (depth : Nat) : List Token → List Name
    | [] => []
    | t :: ts => match t.tok with
      | .indent _ => go (depth + 1) ts
      | .dedent => go (depth - 1) ts
      | .ident w =>
        let own := if (w == "def" || w == "comptime") && depth ≤ 1 then
            match ts.head?.map (·.tok) with
            | some (.ident x) => [x]
            | _ => []
          else []
        own ++ go depth ts
      | _ => go depth ts

/-- The items of a file, in the order of its text. The first error in the
text of the file or at file scope is kept apart (`firstFileError`): it
comes after what is wrong with the items before its line. -/
structure FileItems where
  items : List Item
  error : Option SyntaxError

/-- Cuts the text of a file into its items. -/
def fileItems (source : String) : FileItems := Id.run do
  let lexed := lexAll source
  let mut items : List Item := []
  let mut error := firstFileError lexed
  for piece in joinDecorators (fileScopePieces 0 [] lexed.tokens) do
    match itemsOf piece with
    | .ok is => items := is.reverse ++ items
    | .error e => if error.all (e.line < ·.line) then error := some e
  return ⟨items.reverse, error⟩

end MojoGrimoire.Parse
