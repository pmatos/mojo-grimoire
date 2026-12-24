import MojoGrimoire.Core.TextSearch
import MojoGrimoire.Parse.String
import MojoGrimoire.Parse.Numbers

/-!
The functions of the prelude that read a text (#1820): `ord`, `ascii`, `atol`,
`atof` and `Float64(t)`, and the constants of `String`, such as
`String.digits`, each a literal. The functions are operations on their first
argument (`MojoGrimoire.Check.TextOp`).
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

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

/-- The text that the bytes of the inferred argument of `f` spell, when `f`
converts bytes (`decodeKeywords`), as a `String`. -/
def decodedText (f : Name) (args : Thunk (List (Expr × Option Ty))) : Option (Expr × Option Ty) := do
  let some (.text (.decode _)) := stringOp f | none
  let [r] := args.get | none
  return (.call f [(given byteSpan (borrowedTransfer r.1, r.2)).1], some .string)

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
  | [] => if f == "StaticString" then return staticOf (.str "") else none
  | [r] =>
    let exp := if f == "StaticString" then staticText else textSpan
    if r.2 == some exp then return r
    givenText exp r
  | _ => none

/-- The constant of `String` that the member `m` is, by either of its two
names (`textConstants`). -/
def textConstant? (m : Name) : Option String :=
  textConstants.lookup m <|> (textConstants.find? fun (x, _) => x.toUpper == m).map (·.2)

/-- The constant of `String` that the place `p` is, where no variable hides
the type's name: `String.digits`, or `s.digits` of a variable `s` that holds
a `String`. -/
def TyEnv.textMember (prog : Program) (env : TyEnv) : Place → Option (Expr × Option Ty)
  | .field (.var x) m => do
    match env.lookup x with
    | some t => guard (t == .string)
    | none => guard (x == "String" && builtinName prog x)
    let s ← textConstant? m
    return (.str s, some (.str s))
  | _ => none

end MojoGrimoire.Parse
