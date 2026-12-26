import MojoGrimoire.Check.ForeignTexts
import MojoGrimoire.Parse.TextValues
import MojoGrimoire.Parse.TupleTypes
import MojoGrimoire.Check.Env
import MojoGrimoire.Check.WriteCalls
import MojoGrimoire.Core.Keywords

/-!
Uses of a text for C, Mojo's `CStringSpan`, as calls of the operations on it
(#2086, `MojoGrimoire.Check.foreignSig`): what the type of an argument or of a
receiver tells.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The inferred text for C `r` as a `String`, and any other value as it is. -/
def writtenForeign (r : Expr × Option Ty) : Expr × Option Ty :=
  if r.2.any isForeignText then (.call foreignString [r.1], some .string) else r

/-- The type of what a text shows of the inferred `r`: a `String` for a text
for C. -/
def shownTy (r : Expr × Option Ty) : Option Ty := (writtenForeign r).2

/-- The place that the inferred `e` is, or one that holds its value. -/
def heldForeign (e : Expr) : Place :=
  match e with
  | .place p => p
  | e => .deref "$refPointer" e

/-- The argument `r` of `print` or `String`, inferred: a text for C is shown as a view, so
that what it points to lives until it is written, and any other pointer as its address. -/
def shownForeign (r : Expr × Option Ty) : Expr × Option Ty :=
  if r.2.any isForeignText then (.method (heldForeign r.1) shownMethod [], none)
  else if r.2.any isPointer then (.method (heldForeign r.1) pointerText [], some .string) else r

/-- What `repr` gives for the pointer `e` of the type `t`: whether its target may change, the type of
that, and the address (#1822). -/
def pointerRepr (prog : Program) (e : Expr) (t : Option Ty) : Option Expr := do
  let some (.listIter u (.pointer k _)) := t | none
  guard (!t.any isForeignText)
  let changing ← match k with | .changing => some "True" | .reading => some "False" | _ => none
  let target ← typeText (structText prog 64) 1 u
  pure (.call "String" [.str s!"Pointer[mut={changing}, {target}, address_space=AddressSpace.generic](",
    .method (heldForeign e) pointerText [], .str ")"])

/-- The call of the prelude's function `f` with the inferred `args`, when one
of them is a text for C: its length, its text, or what `repr` writes. No other
call infers `args` here, since calls in calls would take time that doubles. -/
def foreignTextCall (prog : Program) (f : Name) (args : Thunk (List (Expr × Option Ty))) :
    Option (Expr × Option Ty) := do
  guard (["len", "repr", "String"].contains f && builtinName prog f)
  let [(e, t)] := args.get | none
  if f == "repr" then
    if let some text := pointerRepr prog e t then return (text, some .string)
  guard (t.any isForeignText)
  match f with
  | "len" => some (.call foreignLength [e], some .int)
  | "repr" => some (.call foreignRepr [e], some .string)
  | "String" => some (writtenForeign (e, t))
  | _ => none

/-- The operator `op` on the inferred `a` and `b`, the first a text
for C: two are equal when their bytes are, and they have no order. -/
def foreignComparison (op : BinOp) (a b : Expr × Option Ty) : Option (Expr × Option Ty) := do
  guard (a.2.any isForeignText)
  unless b.2.any isForeignText do
    if op == .eq || op == .ne then return (.call (noMatchName (stringCallee "__eq__")) [a.1, b.1], none) else none
  let same := Expr.call foreignSame [a.1, b.1]
  match op with
  | .eq => some (same, some .bool)
  | .ne => some (.unary .not same, some .bool)
  | _ => if compares op then some (.call isNotCall [a.1], none) else none

/-- The view of the bytes of the text for C at `p`, without the zero one. -/
def foreignBytes (p : Place) : Expr × Option Ty :=
  (.method p bytesMethod [], some (.listIter (.num (.int .uint8)) (.view .reading)))

/-- The text `text` and the inferred arguments `rs` of `format`, with values that can be written in the
place of the texts for C among them: the characters of each, and after all arguments its `repr`, which a field that
asks for that writes as it is. There is none when the text is no literal, which must then
have no such field. -/
def formattedForeign (text : Expr) (rs : List (Expr × Option Ty)) : Option (Expr × List (Expr × Option Ty)) := do
  let .str s := text | none
  let foreign := (rs.zipIdx.filter (·.1.2.any isForeignText)).map (·.2)
  let shown := rs.map writtenForeign
  let some pieces := (formatTemplate s rs.length).toOption | return (text, shown)
  let written : FormatPiece → String
    | .text t => (t.replace "{" "{{").replace "}" "}}"
    | .field i false => s!"\{{i}}"
    | .field i true => match foreign.idxOf? i with
      | some k => s!"\{{rs.length + k}}"
      | none => s!"\{{i}!r}"
  if pieces.all fun p => !(p matches .field _ true) then return (text, shown)
  let reprs := foreign.filterMap fun i => rs[i]?.map fun r => (Expr.call foreignRepr [r.1], some Ty.string)
  return (.str (String.join (pieces.map written)), shown ++ reprs)

/-- The method `m` with the inferred arguments `args` of the place `p` of the
type `t`, when `p` is a text for C, or a literal or a `StaticString` that gives
one, or a pointer that becomes one. No other method infers `args` here. -/
def foreignMethod (prog : Program) (p : Place) (t : Option Ty) (m : Name) (args : Thunk (List (Expr × Option Ty))) :
    Option (Expr × Option Ty) := do
  let t ← t
  if m == textAtMethod then
    -- Only a pointer to characters of C makes a text for C.
    guard (args.get.isEmpty && !(t matches .listIter (.num (.int .cChar)) (.pointer ..)))
    return (.call (noMatchName "CStringSpan") [], none)
  if m == bytesAtMethod then
    guard (args.get.isEmpty && !(t matches .listIter (.num (.int .cChar)) (.pointer ..) | .listIter (.num (.int .uint8)) (.pointer ..)))
    return (.call (noMatchName "String") [], none)
  -- `ptr` of an array is `unsafe_ptr` under another name.
  if m == "ptr" && t matches .array .. && args.get.isEmpty then
    return (.method p "unsafe_ptr" [], (methodSig prog t "unsafe_ptr" 0).toOption.map (·.result))
  if m == "as_c_string_span" && args.get.isEmpty && (t matches .str _ || t == staticText || p matches .field _ "$text") then
    let text := match p with
      | .deref _ e => e
      | p => .place p
    return (.call literalForeign [(textOf (text, some t)).1], some lastingForeignText)
  let e := Expr.place p
  -- What a view shows need not end with a zero byte.
  if m == "as_c_string_span" && args.get.isEmpty && isTextSpan t then return (.call literalForeign [e], some lastingForeignText)
  guard (isForeignText t)
  -- It has no elements.
  if (sliceOf m).isSome then return (.place (.index p (.int 0)), none)
  match m, args.get with
  | "__len__", [] => return (.call foreignLength [e], some .int)
  | "as_bytes", [] => return foreignBytes p
  | "__eq__", [b] => foreignComparison .eq (e, some t) b
  | "__ne__", [b] => foreignComparison .ne (e, some t) b
  | "write_to", [(w, u)] =>
    guard (u.any (conformsTo prog · "Writer"))
    return (.call stringWritePart [w, .call foreignString [e]], some .noneType)
  | "__iter__", [] => return (.call isNotCall [e], none)
  | "write_repr_to", [(w, u)] =>
    guard (u.any (conformsTo prog · "Writer"))
    return (.call stringWritePart [w, .call foreignRepr [e]], some .noneType)
  | _, _ => none

/-- The call of `CStringSpan` with `args`: the text at a pointer to a character
of C. -/
def foreignTextMade (args : List Expr) : Expr :=
  match args.map splitKeyword with
  | [(some "unsafe_from_ptr", p)] => .method (heldForeign p) textAtMethod []
  | es => .call (noMatchName "CStringSpan") (es.map (·.2))

end MojoGrimoire.Parse
