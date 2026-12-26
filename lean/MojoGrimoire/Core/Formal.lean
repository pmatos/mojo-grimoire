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

/-- The mark of a default value that a function type keeps by its declaration. No source can write
it. -/
def keptMark : Name := "$given "

/-- The default value of the parameter `x` of the declaration `key` as a function type keeps it, when it
is no literal: the function runs or makes it for each call that leaves the argument out. -/
def keptDefault (key x : Name) : Expr := .call (keptMark ++ key ++ " " ++ x) []

/-- The declaration and the parameter whose default value `e` stands for (`keptDefault`). -/
def keptDefault? : Expr → Option (Name × Name)
  | .call f [] => if !f.startsWith keptMark then none else match (f.drop keptMark.length).toString.splitOn " " with
    | [key, x] => some (key, x)
    | _ => none
  | _ => none

/-- The text `s` as a literal that holds letters, digits and escapes alone, `\U` with eight digits.
So nothing in it reads as a part of a function type. -/
def plainLiteral (s : String) : String :=
  let digits (n : Nat) : String := String.ofList (Nat.toDigits 16 (16 ^ 8 + n) |>.drop 1)
  let one (c : Char) : String := if c.isAlphanum then c.toString else "\\U" ++ digits c.toNat
  "\"" ++ String.join (s.toList.map one) ++ "\""

/-- The text that the literal `s` writes (`plainLiteral`). -/
def plainText (s : String) : String :=
  let digit (c : Char) : Nat := if c.isDigit then c.toNat - '0'.toNat else c.toNat - 'a'.toNat + 10
  let one (part : String) : List Char :=
    Char.ofNat ((part.toList.take 8).foldl (fun n c => 16 * n + digit c) 0) :: part.toList.drop 8
  match ((s.drop 1).dropEnd 1).toString.splitOn "\\U" with
  | [] => ""
  | part :: parts => String.ofList (part.toList ++ parts.flatMap one)

/-- The text of the default value `e` in a function type, if it is one that
a type can hold: an integer, a Boolean literal, a text (`plainLiteral`), a value
that is computed when the program is compiled (#1689), or one that the type keeps by its declaration (`keptDefault`). -/
def defaultText? : Expr → Option String
  | .int n => some (toString n)
  | .unary .neg (.int n) => some (toString (-n))
  | .bool b => some (if b then "True" else "False")
  | .num (.int x) => some (toString x.toInt)
  | .str s => some (plainLiteral s)
  | .call f [] => some (if f.startsWith keptMark then f else f ++ "()")
  | _ => none

/-- The default value of the text `s` (`defaultText?`). -/
def textDefault? (s : String) : Option Expr :=
  if s.startsWith keptMark then some (.call s []) else
  if s == "True" then some (.bool true) else if s == "False" then some (.bool false) else
    if s.startsWith "\"" then some (.str (plainText s)) else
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

/-- What the name of a `var` parameter ends with in the type of a function that a function type bounds: a call
of the function takes its argument directly, with no place between that the call makes. -/
def directMark : Name := "$direct"

/-- The parameter for which a function type holds the name `x`
(`Formal.encode`). -/
def typeFormal : Option Name → Formal
  | none => { name := "", kind := .positional }
  | some x =>
    let x := if x.endsWith directMark then (x.dropEnd directMark.length).toString else x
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
