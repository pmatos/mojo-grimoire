import MojoGrimoire.Comptime.LiteralType

/-!
Parameters of the type of a literal (#1946): `def f(a: IntLiteral)`.

`IntLiteral` alone is an open type: its one parameter is the literal itself. So
such a function has a copy for each literal that its calls give, and there the
parameter is a name for the literal, as a variable of the type `type_of(3)` is:
`var x: Int8 = a` rounds it as it would `300`. A value that is no literal tells
nothing of the parameter, so it does not fit. A parameter in brackets,
`f[n: IntLiteral]`, is a constant of the ordinary type
(`tests/sweep/type-of/README.md`).

The pass that checks every declaration reads the body with one literal for all.
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- The type of literals `s` with its parameter under the name `x`, as the type of
an argument. -/
def literalApplied (s x : Name) : Ty := .struct (s ++ "[" ++ x ++ "]")

/-- The name of the open parameter that the type of literals `s` has for the argument
that `pre` names. -/
def literalSlot (pre : String) : Name := pre ++ "_value"

/-- Whether `s` is the type of literals, which the program `p` does not declare
itself. -/
def namesLiterals (p : Program) (s : Name) : Bool :=
  literalTypes.contains s && !p.structs.any (·.name == s) && !p.constants.any fun c => c.owner.isNone && c.name == s

/-- The type of literals that the type `t` of an argument leaves open, and the name
of its parameter (`literalApplied`). -/
def literalParam? (t : Ty) : Option (Name × Name) := do
  let .struct s := t | none
  let l ← literalTypes.find? fun l => s.startsWith (l ++ "[_")
  let x := ((s.drop (l.length + 1)).dropEnd 1).toString
  guard (x.endsWith "_value" && (x.toList[1]?).any (·.isDigit))
  pure (l, x)

/-- The ordinary type of a value made from a literal of the type `l`. -/
def ordinaryOf (l : Name) : Ty := ordinaryType (.struct (l ++ "["))

/-- The type of literals that `t` is, with its parameter left open: `IntLiteral` or `IntLiteral[_]`. -/
def literalsIn? (p : Program) : Ty → Option Name
  | .struct s =>
    let l := if s.endsWith "[_]" then (s.dropEnd 3).toString else s
    if namesLiterals p l then some l else none
  | _ => none

/-- The literal of the type `l` that `e` is, or becomes: a `FloatLiteral` can be made
of `3`. -/
def literalAs? (l : Name) (e : Expr) : Option Expr :=
  if l == "StringLiteral" then (literalText? e).map (.str ·) else
  match plainNorm e with
  | .int none p => p.const?.bind fun n =>
    if l == "IntLiteral" then some (.int n) else some (.num (.literal (.finite n)))
  | .float x => if l == "FloatLiteral" then some (.num (.literal x)) else none
  | _ => none

/-- What the name of a variable stands for that is declared with the type `l` of
literals and has the value `e`, where a conversion makes that literal: `1.0` for
`var x: FloatLiteral = 1`. -/
def convertedLiteral? (l : Name) (e : Expr) : Option Meaning := do
  guard (l == "FloatLiteral" && (literalAs? "IntLiteral" e).isSome)
  let t ← literalType? (← literalAs? l e)
  pure (.value (← literalOf? t) t)

/-- The literal of the type `l` that stands for all where a declaration is checked. -/
def anyLiteral (l : Name) : Expr :=
  if l == "StringLiteral" then .str "literal" else if l == "IntLiteral" then .int 1 else .num (.literal (.finite (3 / 2)))

/-- What the argument `e` tells of the parameter of the type `t` of literals. -/
def literalGiven? (t : Ty) (e : Expr) : Option (Name × Meaning) := do
  let (l, x) ← literalParam? t
  pure (x, .value (← literalAs? l e) (ordinaryOf l))

/-- The type `h[args]` of the literal that the name in the brackets stands for among
the names `names`. -/
def appliedLiteral? (names : List (Name × Meaning)) (h : Name) (args : List BracketArg) : Option Ty := do
  let [(none, .place (.var x))] := args | none
  let _ ← literalParam? (literalApplied h x)
  let .value e _ ← names.lookup x | none
  literalType? e

/-- The type of the parameter that `t`, the type of a literal, is of: one that is
written there as `written` takes a value of the ordinary type, of which the body
uses none (`literalNamed?`). -/
def takenType (written t : Ty) : M Ty :=
  if (literalParam? written).isSome then pure (ordinaryType t) else storedType t

/-- The literal that the parameter `p` is a name for, among the names `names`. -/
def literalNamed? (p : Param) (names : List (Name × Meaning)) : Option Meaning := do
  let (_, x) ← literalParam? p.ty
  let .value e _ ← names.lookup x | none
  pure (.value e (← literalType? e))

end MojoGrimoire.Comptime
