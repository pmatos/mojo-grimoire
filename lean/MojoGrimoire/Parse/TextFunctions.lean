import MojoGrimoire.Core.Moves
import MojoGrimoire.Core.TextSearch
import MojoGrimoire.Parse.String
import MojoGrimoire.Parse.Numbers
import MojoGrimoire.Parse.LibraryKeywords
import MojoGrimoire.Parse.Iterators

/-!
The functions of the prelude that read a text (#1820): `ord`, `ascii`, `atol`,
`atof` and `Float64(t)`, and the constants of `String`, such as
`String.digits`, each a literal. The functions are operations on their first
argument (`MojoGrimoire.Check.TextOp`).
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The call of a function `m` of the type `Codepoint` that makes a character, named on the type or on a value of
it: `ord` of a text, and `from_u32` of a number. -/
def codepointMade (m : Name) (values : List Expr) : Option Expr :=
  if m == "ord" then some (.call "Codepoint" values)
  else if m == "from_u32" then some (.call (stringCallee (textFunctionName m)) values) else none

/-- The call of the prelude's function `f` on the inferred arguments `args`,
the first of them a text, or none when `f` is no such function. `ord` has
several forms, so arguments that do not fit it are those of a call that no
form takes, as is a literal that is not one codepoint. -/
def textFunction (prog : Program) (f : Name) (args : Thunk (List (Expr × Option Ty))) :
    Option (Expr × Option Ty) := do
  guard (["ord", "ascii", "atol", "atof"].contains f && builtinName prog f)
  let rs := args.get
  let one : Expr → Bool
    | .str s => s.length == 1
    | _ => true
  if f == "ord" && !(rs.length == 1 && rs.all fun r => (textTy r.2 || viewsText r.2) && one r.1) then
    return (.call (noMatchName f) (rs.map (borrowedTransfer ·.1)), none)
  match rs with
  | (e, t) :: rest =>
    let u := if textTy t || viewsText t then t else some .string
    return receiverCall u (textFunctionName f) e (rest.map (·.1))
  | [] => return (.call (stringCallee (textFunctionName f)) [], none)

/-- Whether the inferred `e` gives the bytes of a literal, or a part of them,
which never die. -/
def lastingBytes : Expr → Bool
  | .call f [.str _] => (stringOp f).any fun op => (op matches .view .bytes)
  | .method (.deref _ e) m _ => (sliced m).isSome && lastingBytes e
  | _ => false

/-- The text that the bytes of the inferred argument of `f` spell, when `f`
converts bytes (`decodeKeywords`), as a `String` or a view of them. A list
literal is one of bytes, and an iterator that a function makes has none. -/
def TyEnv.decodedText (prog : Program) (env : TyEnv) (f : Name) (args : Thunk (List (Expr × Option Ty))) :
    Option (Expr × Option Ty) := do
  if let some x := decodeKeywords.find? (staticBytes · == f) then
    let [(e, _)] := args.get | none
    return if lastingBytes e then staticOf (.call (stringCallee (textFunctionName x)) [e])
      else (.call (noMatchName "StaticString") [borrowedTransfer e], none)
  let t ← match stringOp f with
    | some (.text op) => if op.operand == byteSpan then some Ty.string else none
    | some (.view (.decode _)) => some textSpan
    | _ => none
  let [(e, u)] := args.get | none
  let made : Bool := match e with | .call g _ => (iteratorOutside g).isSome | _ => false
  if made || u.any isIteratorTy || e matches .list .unknown [] then
    return (.call (noMatchName (if t == .string then "String" else "StringSpan")) (iteratorLeaves 64 e), none)
  if e matches .list .. then
    let (e, _) := env.retype prog (.list (.num (.int .uint8))) e
    return (.call f [.method (.deref "$refWhole" e) wholeSlice []], some t)
  return (.call f [(given byteSpan (borrowedTransfer e, u)).1], some t)

/-- The `Codepoint` that the inferred `args` make (#1820): the one codepoint of
a text, whose number `ord` reads, or the character of a byte. Arguments of
other types fit no form. -/
def codepointConversion (prog : Program) (f : Name) (args : Thunk (List (Expr × Option Ty))) :
    Option (Expr × Option Ty) := do
  guard (f == "Codepoint" && builtinName prog f)
  let make (e : Expr) := (Expr.call codepointName [e], some codepointTy)
  match args.get with
  | [(.int n, _)] => return make (.unary (.cast (.int .uint32)) (.num (.ofInt (.int .uint8) n)))
  | [(.str s, _)] =>
    let [c] := s.toList | none
    return make (.num (.ofInt (.int .uint32) c.toNat))
  | [(e, t)] =>
    if t == some (.num (.int .uint8)) then return make (.unary (.cast (.int .uint32)) (borrowedTransfer e))
    guard (t != some codepointTy)
    if !(textTy t || viewsText t) then return (.call (noMatchName f) [borrowedTransfer e], none)
    return make (.unary (.cast (.int .uint32)) (receiverCall t (textFunctionName "ord") e []).1)
  | rs => return (.call (noMatchName f) (rs.map (borrowedTransfer ·.1)), none)

/-- The conversion of the inferred `args` to a type of views of a text
(#1820): `StringSpan(t)`, or `StaticString(t)` of a literal. -/
def textConversion (prog : Program) (f : Name) (args : Thunk (List (Expr × Option Ty))) :
    Option (Expr × Option Ty) := do
  guard ((findStruct prog f).isNone && (findFun prog f).isNone && ["StringSpan", "StringSlice", "StaticString"].contains f)
  match args.get with
  | [] => return if f == "StaticString" then staticOf (.str "") else (.call (noMatchName f) [], none)
  | [r] =>
    let exp := if f == "StaticString" then staticText else textSpan
    if r.2 == some exp then return r
    return (givenText exp r).getD (.call (noMatchName f) [borrowedTransfer r.1], none)
  | rs => return (.call (noMatchName f) (rs.map (borrowedTransfer ·.1)), none)

/-- The constant of `String` that the member `m` is, by either of its two
names (`textConstants`). -/
def textConstant? (m : Name) : Option String :=
  textConstants.lookup m <|> (textConstants.find? fun (x, _) => x.toUpper == m).map (·.2)

/-- The constant of `String` that the place `p` is, where no variable hides
the type's name: `String.digits`, or `s.digits` of a variable or a field `s`
that holds a `String`. -/
def TyEnv.textMember (prog : Program) (env : TyEnv) : Place → Option (Expr × Option Ty)
  | .field (.var x) m => do
    match env.lookup x with
    | some t => guard (t == .string)
    | none => guard (x == "String" && builtinName prog x)
    constant m
  | .field q m => do
    guard (q.isPath && env.placeTy prog q == some .string)
    constant m
  | _ => none
where
  /-- The constant `m`, a literal. -/
  constant (m : Name) : Option (Expr × Option Ty) := (textConstant? m).map fun s => (.str s, some (.str s))

end MojoGrimoire.Parse
