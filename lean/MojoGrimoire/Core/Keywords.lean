import MojoGrimoire.Core.Equality
import MojoGrimoire.Core.Origin

/-!
Keyword arguments (#1740): how a call names the parameter that an argument
is for, `f(b=1, a=2)`, and how a declaration says which of its parameters
take a name.

A program holds such an argument as a call of a name that no source can
write, until inference binds the call's arguments to its parameters
(`MojoGrimoire.Parse.bindCalls`). What a call becomes then is another
such name: of the callee whose parameters its arguments fill, or of the
reason why they fill none.
-/

namespace MojoGrimoire.Core

/-- Where the markers `/` and `*` stand in a parameter list, by the number
of parameters written before each: those before `/` take no name, and those
after `*` take nothing else. `refs` holds the origin of each parameter written
with one, `ref [o] x: T`: the places that its argument is one of (#1822). For
the choice among overloads, `brackets` is the number of parameters that the
declaration has in brackets, one that takes any number of values counting as
two, and `generic` names the parameters whose type is one of those and may be
any type (#1917), `literals` those whose type is one of a literal (#1946), and `converted` counts the values in
brackets that become others there, which cost what the conversion of a literal does. `pack` tells how many
parameters are written before `*a: *Ts`, and how many arguments stand for it.
`keywords` is the type of the values that the last parameter, `var **k: X`, takes.
`implicit` says that the declaration stands for an initializer declared `@implicit`
where a call chooses among some with parameters in brackets.
`supplied` tells the default of a trait beside a method of the struct for the same
calls, which does not stand for it (#2056). `claimed` tells, of a struct, that a claim
makes it copyable, whatever its fields are (#1945). -/
structure Markers where
  slash : Option Nat := none
  star : Option Nat := none
  refs : List (Name × List OriginPart) := []
  brackets : Nat := 0
  generic : List Name := []
  converted : Nat := 0
  literals : List Name := []
  pack : Option (Nat × Nat) := none
  keywords : Option Ty := none
  implicit : Bool := false
  supplied : Bool := false
  claimed : Bool := false
  deriving BEq, Repr

/-- Whether the parameter at the index `i` stands after `*`, so that only
its name gives it an argument. -/
def Markers.keywordOnly (m : Markers) (i : Nat) : Bool := m.star.any (· ≤ i)

/-- The start of the name that an argument given by keyword is a call of. -/
def keywordPrefix : String := "$keyword "

/-- The argument `x=e`. -/
def keywordArg (x : Name) (e : Expr) : Expr := .call (keywordPrefix ++ x) [e]

/-- The parameter that the callee `f` names, if it marks an argument given
by keyword (`keywordArg`). -/
def keywordName? (f : Name) : Option Name :=
  if f.startsWith keywordPrefix then some (f.drop keywordPrefix.length).toString else none

/-- The name of the parameter `x` that takes its argument in brackets. -/
def inBrackets (x : Name) : Name := "[" ++ x ++ "]"

/-- The name that the argument `e` gives, if it is one given by keyword,
and its value. -/
def splitKeyword : Expr → Option Name × Expr
  | .call f [e] => match keywordName? f with
    | some x => (some x, e)
    | none => (none, .call f [e])
  | e => (none, e)

/-- The start of the name of a callee that `givenCallee` makes. -/
def givenPrefix : String := "$given "

/-- The callee of a call of the library's function `f` whose last arguments
fill the parameters `xs`, those that only a keyword reaches. The parameters
that the call leaves out are then known. -/
def givenCallee (xs : List Name) (f : Name) : Name :=
  if xs.isEmpty then f else givenPrefix ++ ",".intercalate xs ++ " " ++ f

/-- The parameters that the last arguments of a call of `f` fill, and the
function that it calls (`givenCallee`). -/
def givenNames (f : Name) : List Name × Name :=
  if !f.startsWith givenPrefix then ([], f) else
  match (f.drop givenPrefix.length).toString.splitOn " " with
  | [xs, g] => (xs.splitOn ",", g)
  | _ => ([], f)

/-- The parameter that holds the place of the call of an assert, which no assert of the
library declares: `MojoGrimoire.Parse.placeAsserts` gives it. -/
def placeKeyword : Name := "_call_place"

/-- The start of what stands for the place of a call among the names of `givenCallee`, and
in the name of the function that the call runs. -/
def placeMark : String := "@"

/-- The end of the name of the function that an assert calls which is given a place, as its
last argument. -/
def spotMark : String := "+"

/-- The name of `SourceLocation` in a program that does not import it, which it cannot
write. -/
def hiddenLocation : Name := "SourceLocation[]"

/-- The place in the name `f` of a function that an assert at a place calls, or `?`, and the
name without it and without `spotMark`. -/
def placeOf (f : Name) : String × Name := match (f.dropSuffix spotMark).toString.splitOn placeMark with
  | [g, place] => ("?.mojo:" ++ place, g)
  | _ => ("?", f)

/-- The callee that stands for the indices of a subscript, when they are
several or one is given by keyword. -/
def indicesCall : Name := "$indices"

/-- The indices `args` of a subscript, as the one index of its place. -/
def indices (args : List Expr) : Expr := .call indicesCall args

/-- The index of the place `s[i, …]`, whose indices after `i` are `rest`:
`s[i,]` is `s[i]`. -/
def indexOf (i : Expr) (rest : List Expr) : Expr :=
  if rest.isEmpty then i else indices (i :: rest)

/-- The indices that the index `i` of a place stands for, if it is one of
several (`indices`). -/
def indices? : Expr → Option (List Expr)
  | .call f args => if f == indicesCall then some args else none
  | _ => none

/-- The callee that stands for the indices of a subscript once they are bound:
one for each parameter of the getter, in its order. -/
def boundIndicesCall : Name := "$bound"

/-- Whether the callee `f` stands for the indices of a subscript once they are
bound, to whatever declarations (`indicesFor`). -/
def isBoundIndices (f : Name) : Bool := f == boundIndicesCall || f.startsWith (boundIndicesCall ++ " ")

/-- Whether `i` holds the indices of a subscript once they are bound. -/
def severalIndices (i : Expr) : Bool := if let .call f _ := i then isBoundIndices f else false

/-- Why the arguments of a call do not fill the parameters of its callee:
the parameter `x`, which has no default value, is not filled; a positional
argument has no parameter; the keyword `x` fills none; or `*e` is given to a
callee that does not take any number of arguments in its place, or `*e` gives no elements
that the parameter takes; or a function converts to a type that only a function's name converts to, and a
place holds it (`held`), or to one to which the conversion is wrong (`broken`), since it changes a value that
cannot change where `changes` says so (#1917). -/
inductive Misbinding where
  | missing (x : Name)
  | extra
  | unexpected (x : Name)
  | unpack
  | elements
  | held
  | broken (changes : Bool)
  deriving BEq, Repr

/-- The callee of a call whose arguments do not bind, by the reason. -/
def misboundCallee : Misbinding → Name
  | .missing x => "$missing " ++ x
  | .extra => "$extra"
  | .unexpected x => "$unexpected " ++ x
  | .unpack => "$misused"
  | .elements => "$elements"
  | .held => "$held function"
  | .broken changes => if changes then "$wrong change" else "$wrong conversion"

/-- The reason that the callee `f` stands for, if it is one of a call whose
arguments do not bind (`misboundCallee`). -/
def misbinding? (f : Name) : Option Misbinding :=
  if !f.startsWith "$" then none
  else if f.startsWith "$missing " then some (.missing (f.drop 9).toString)
  else if f == "$extra" then some .extra
  else if f == "$misused" then some .unpack
  else if f == "$elements" then some .elements
  else if f.startsWith "$unexpected " then some (.unexpected (f.drop 12).toString)
  else [.held, .broken true, .broken false].find? (misboundCallee · == f)

/-- The method `m` in an instance of a generic function: `views` gives, for
each type argument, the declaration that stands for its type parameter,
whose names the call's keywords are. -/
def viaMethod (views : List (Name × Name)) (m : Name) : Name :=
  "$via " ++ "\n".intercalate (views.map (fun (s, a) => s ++ "=" ++ a) ++ [m])

/-- The method that `m` names, and what stands for each type argument if it
is one of an instance (`viaMethod`). -/
def viaParts (m : Name) : List (Name × Name) × Name :=
  if !m.startsWith "$via " then ([], m) else
    let parts := (m.drop 5).toString.splitOn "\n"
    (parts.dropLast.filterMap fun v => match v.splitOn "=" with
      | [s, a] => some (s, a)
      | _ => none, parts.getLastD "")

/-- What stands in `viaMethod` in the place of a declaration that the program does not hold: the method
`g` that meets one of its methods, whose key is `key` and whose parameters have the names `names`. -/
def metView (g key : Name) (names : List Name) : Name := "$met " ++ ",".intercalate (g :: key :: names)

/-- The parts of a view that names a method itself (`metView`). -/
def metParts? (a : Name) : Option (Name × Name × List Name) :=
  if !a.startsWith "$met " then none else
    match (a.drop 5).toString.splitOn "," with
    | g :: key :: names => some (g, key, names)
    | _ => none

/-- The callee `f` of a call whose arguments are bound, so that `f` names
one declaration: its internal name, even of the first of a set of
overloads, which bears the name that the set shares. -/
def boundCallee (f : Name) : Name := "@" ++ f

/-- The declaration that the callee `f` names, if the arguments of the call
are bound (`boundCallee`). -/
def boundName? (f : Name) : Option Name :=
  if f.startsWith "@" then some (f.drop 1).toString else none

end MojoGrimoire.Core
