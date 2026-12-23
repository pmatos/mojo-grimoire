import MojoGrimoire.Core.TextNumbers

/-!
The template of `format` on a String or a literal (#238): its text, with
each replacement field `{…}` naming an argument, by position or in turn,
and how to write it. The pin reads a template from the left and stops at
its first error, which a String's `format` raises and a literal's
reports when the program is compiled (`tests/sweep/string-literals/format_*`,
`tests/sweep/string-members/format_*`).
-/

namespace MojoGrimoire.Core

/-- A piece of a template: text written as it is, or the argument at
`index`, written as `print` writes it or, when `repr`, as its
representation (`{!r}`). -/
inductive FormatPiece where
  | text (s : String)
  | field (index : Nat) (repr : Bool)
  deriving DecidableEq

/-- What a template has used so far: the next argument taken in turn,
and whether a field named an argument by position. -/
structure FormatState where
  next : Nat := 0
  automatic : Bool := false
  manual : Bool := false

/-- The error of a `{` that no `}` closes, or one that another `{` follows
before its `}`. -/
def unclosedField : String := "there is a single curly { left unclosed or unescaped"

/-- The error of a `}` that is neither doubled nor closes a field. -/
def strayClose : String := "there is a single curly } left unclosed or unescaped"

/-- The error of a template that takes arguments both in turn and by
position. -/
def mixedIndexing : String := "Cannot both use manual and automatic indexing"

/-- The field whose text is `body`, among `n` arguments, given the state
`st`. A `!` starts a conversion, `r` or `s`, checked first. An empty name
takes the next argument in turn. Any other name is the position that
`Int(name)` gives, or names a keyword argument, which `format` has none
of. A template may not mix the two ways. -/
def formatField (n : Nat) (st : FormatState) (body : String) :
    Except String (FormatPiece × FormatState) := do
  let (name, conv) := match body.splitOn "!" with
    | [name] => (name, none)
    | name :: rest => (name, some ("!".intercalate rest))
    | [] => (body, none)
  let repr ← match conv with
    | none | some "s" => pure false
    | some "r" => pure true
    | some "" => throw "Empty conversion flag."
    | some c => throw s!"Conversion flag \"{c}\" not recognized."
  if name.isEmpty then
    if st.manual then throw mixedIndexing
    if st.next ≥ n then throw "Automatic indexing require more args in *args"
    return (.field st.next repr, { st with next := st.next + 1, automatic := true })
  match integerOfText name with
  | .error _ => throw s!"Index {name} not in kwargs"
  | .ok k =>
    if k < 0 || k ≥ n then throw s!"Index {k} not in *args"
    if st.automatic then throw mixedIndexing
    return (.field k.toNat repr, { st with manual := true })

/-- The pieces of the characters `cs` of a template among `n` arguments,
from the left, or its first error, given `fuel` steps, as many as `cs`
has characters: each step reads at least one. -/
def formatPieces (n : Nat) : Nat → FormatState → List Char → Except String (List FormatPiece)
  | _, _, [] => pure []
  | 0, _, _ :: _ => pure []
  | fuel + 1, st, '{' :: '{' :: rest => do pure (.text "{" :: (← formatPieces n fuel st rest))
  | fuel + 1, st, '}' :: '}' :: rest => do pure (.text "}" :: (← formatPieces n fuel st rest))
  | _ + 1, _, '}' :: _ => throw strayClose
  | fuel + 1, st, '{' :: rest => do
    let body := rest.takeWhile fun c => c != '}' && c != '{'
    let after := rest.drop body.length
    unless after.head? == some '}' do throw unclosedField
    let (piece, st) ← formatField n st (String.ofList body)
    pure (piece :: (← formatPieces n fuel st (after.drop 1)))
  | fuel + 1, st, c :: rest => do pure (.text (String.singleton c) :: (← formatPieces n fuel st rest))

/-- The pieces of the template `text` for `n` arguments, or its first
error. -/
def formatTemplate (text : String) (n : Nat) : Except String (List FormatPiece) :=
  formatPieces n text.length {} text.toList

end MojoGrimoire.Core
