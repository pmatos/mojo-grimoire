import MojoGrimoire.Parse.Parser

/-!
A subscript of a local variable named `List` or `Array` (#232, #1522).

Both are names of the prelude's types that a program may give to a
variable, and `List[i]` is then an element of that variable. The readers
here tell such a subscript from the application of the type, by the names
in scope where it stands, and keep the text of an index that stands where a
type is expected.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- The arithmetic tokens that may form an index in place of a type
argument. Leave brackets for nested applications of `List` and `Array`. -/
def indexWord : Tok → Option String
  | .int k => some (toString k)
  | .ident x =>
    if x == "True" || x == "False" || !keywords.contains x then some x else none
  | .sym s =>
    if s == "(" || s == ")" || (addOps.lookup s).isSome || (mulOps.lookup s).isSome then
      some s
    else none
  | _ => none

/-- Collect a candidate index and its spelling together, stopping at
the first token outside the arithmetic grammar. -/
def indexPrefix (rev : List Token) (text : String) : List Token → List Token × String × List Token
  | [] => (rev.reverse, text, [])
  | t :: ts =>
    match indexWord t.tok with
    | some word => indexPrefix (t :: rev) (text ++ word) ts
    | none => (rev.reverse, text, t :: ts)

/-- Scalar arithmetic only. A call such as `f(1)` can also be written
with these tokens but has a different form. -/
def scalarIndex : Expr → Bool
  | .int _ | .num _ | .bool _ | .place (.var _) => true
  | .unary .neg a => scalarIndex a
  | .binary op a b => op.arith.isSome && scalarIndex a && scalarIndex b
  | _ => false

/-- An index spelling that no struct may have, distinct also from
internal names containing `$`. Bare names still use ordinary lookup. -/
def indexSpelling (s : Name) : Bool :=
  s == "True" || s == "False" || (!s.isEmpty && !s.contains '$' && !Core.Name.isIdentifier s)

/-- In an annotation a local collection name may take a value index
(#1522). The ordinary arithmetic grammar checks the operand. Keep its
spelling in the raw name slot for printing and later resolution against
the receiver type. Leave all other arguments to the type grammar. -/
def collectionArgument (arith : P Expr) (x : Name) (readType : P Ty) : P Ty := do
  let st ← get
  unless st.locals.contains x do return ← readType
  let (words, s, rest) := indexPrefix [] "" st.toks
  unless rest.head?.any (fun t => t.tok == .sym "]" || t.tok == .sym ",") do return ← readType
  -- As an index, a local named List or Array can stand alone.
  -- Reading it as a type would demand brackets of its own.
  let localCollection := (s == "List" || s == "Array") && st.locals.contains s
  unless indexSpelling s || localCollection do return ← readType
  let .ok (e, tail) := arith.run { st with toks := words } | return ← readType
  unless tail.toks.isEmpty && scalarIndex e do return ← readType
  set { st with toks := rest }
  pure (.struct s)

/-- A subscript such as `List[i]` on a local variable, even when followed
by a call, is an ordinary expression. Inference resolves type-shaped
forms such as `List[T]` and `Array[T, n]` by receiver type (#232).
Keep the written type on the index, so the resulting place can be
assigned, called or subscripted again. -/
def collectionApplication (readType : P Ty) (x : Name) : P (Option Ty) := do
  let st ← get
  unless st.locals.contains x && (← peek2) == some (.sym "[") do return none
  -- A local List takes one ordinary index. Only try the type grammar
  -- for a possible type name, type application or function type.
  if x == "List" then
    let _ :: _ :: ⟨.ident y, _⟩ :: t :: _ := st.toks | return none
    if st.locals.contains y then return none
    unless y == "def" || (!keywords.contains y && (t.tok == .sym "]" || t.tok == .sym "[")) do
      return none
  let .ok (t, rest) := readType.run st | return none
  -- With one argument, `Array[i]` is an index.
  if x == "Array" && t.hidden.isSome then return none
  -- The type argument in List[None]() differs from the value in List[None].
  if let .list .unknown := t then
    unless rest.toks.head?.any (·.tok == .sym "(") do return none
  set rest
  return some t

end MojoGrimoire.Parse
