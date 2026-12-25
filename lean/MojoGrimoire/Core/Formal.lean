import MojoGrimoire.Core.Pack

/-!
A parameter as a call sees it (#1740): its name, how an argument may be
given for it, and its default value.

A function type holds all three for each of its parameters, as the text
`def(a: Int, /, b: Int, *, c: Int = 4) thin` gives them. The name that the
type holds for a parameter (`FnParams`) encodes them: a parameter with
nothing to add has its plain name, and any other a name that no source can
write.
-/

namespace MojoGrimoire.Core

/-- How an argument may be given for a parameter: by position alone, by
position or by its name, or by its name alone. A `variadic` one, `*xs`, takes
all the arguments given by position that are left, and `keywords`, `**k`, those
given by name. -/
inductive ParamKind where
  | positional
  | regular
  | keyword
  | variadic
  | keywords
  deriving DecidableEq, Repr

/-- A parameter as a call sees it: its name, how an argument may be given
for it, and its default value, if it has one. -/
structure Formal where
  name : Name
  kind : ParamKind := .regular
  default : Option Expr := none

/-- Whether the parameter takes any number of arguments. -/
def Formal.takesMany (p : Formal) : Bool := p.kind == .variadic || p.kind == .keywords

/-- The text of the default value `e` in a function type, if it is one that
a type can hold: an integer, a Boolean literal, a text, whose characters are given
by their numbers, or a value that is computed when the program is compiled
(#1689). -/
def defaultText? : Expr → Option String
  | .int n => some (toString n)
  | .unary .neg (.int n) => some (toString (-n))
  | .bool b => some (if b then "True" else "False")
  | .num (.int x) => some (toString x.toInt)
  | .str s => some ("'" ++ " ".intercalate (s.toList.map (toString ·.toNat)))
  | .call f [] => some (f ++ "()")
  | _ => none

/-- The default value of the text `s` (`defaultText?`). -/
def textDefault? (s : String) : Option Expr :=
  if s == "True" then some (.bool true) else if s == "False" then some (.bool false) else
    if s.startsWith "'" then some (.str (String.ofList (((s.drop 1).toString.splitOn " ").filterMap (·.toNat?.map Char.ofNat)))) else
    if s.endsWith "()" then some (.call (s.dropEnd 2).toString []) else
    s.toInt?.map fun n => if n < 0 then .unary .neg (.int (-n)) else .int n

/-- The name that a function type holds for the parameter `p`: none for one
with neither a name nor a default value that takes an argument by position
alone. -/
def Formal.encode (p : Formal) : Option Name :=
  let default := (p.default.bind defaultText?).elim "" (" = " ++ ·)
  if p.name == "" && p.kind == .positional && default == "" then none else
    let kind := match p.kind with
      | .positional => "/ "
      | .regular => ""
      | .keyword => "* "
      | .variadic => "** "
      | .keywords => "*** "
    some (kind ++ p.name ++ default)

/-- The parameter for which a function type holds the name `x`
(`Formal.encode`). -/
def typeFormal : Option Name → Formal
  | none => { name := "", kind := .positional }
  | some x =>
    let (x, default) := match x.splitOn " = " with
      | [x, d] => (x, textDefault? d)
      | _ => (x, none)
    if x.startsWith "*** " then ⟨(x.drop 4).toString, .keywords, default⟩
    else if x.startsWith "** " then ⟨(x.drop 3).toString, .variadic, default⟩
    else if x.startsWith "* " then ⟨(x.drop 2).toString, .keyword, default⟩
    else if x.startsWith "/ " then ⟨(x.drop 2).toString, .positional, default⟩
    else ⟨x, .regular, default⟩

/-- The name of the parameter for which a function type holds `x`, if it has
one. -/
def typeParamName? (x : Option Name) : Option Name :=
  some (typeFormal x).name |>.filter (· != "")

/-- The parameters of a function type, as a call sees them. -/
def FnParams.formals (ps : FnParams) : List Formal := ps.toList.map (typeFormal ·.1)

/-- Whether the parameters for which two function types hold the names `x`
and `y` agree: they have the same name when one of the two takes an argument
by its name alone. One that takes any number of arguments agrees only with another such. -/
def keywordsAgree (x y : Option Name) : Bool :=
  let (p, q) := (typeFormal x, typeFormal y)
  if p.takesMany || q.takesMany then p.kind == q.kind else
    p.name == q.name || p.kind != .keyword && q.kind != .keyword

end MojoGrimoire.Core
