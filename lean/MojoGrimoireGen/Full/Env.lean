import MojoGrimoireGen.Basic
import MojoGrimoire.Core.Tuple

/-!
The context of the generator of programs over the whole subset (#501): the
structs and functions declared so far, and the swarm configuration that a
program draws. The variables in scope are in `MojoGrimoireGen.Full.State`.
-/

namespace MojoGrimoireGen.Full

open MojoGrimoire.Core MojoGrimoireGen

/-- The constructs a program may use: each program draws some, as in swarm
testing (Groce et al., ISSTA 2012), which finds more than allowing all. -/
structure Features where
  structs : Bool := true
  deinits : Bool := true
  methods : Bool := true
  lists : Bool := true
  calls : Bool := true
  refs : Bool := true
  transfers : Bool := true
  loops : Bool := true
  /-- Whether some loops are `for` loops, whether loops hold `break` and
  `continue`, and whether lists hold structs and tuples. -/
  fors : Bool := false
  exits : Bool := false
  owners : Bool := false
  /-- The number types that the program uses besides `Int`. -/
  numbers : List NumTy := []
  strings : Bool := false
  tuples : Bool := false
  optionals : Bool := false
  conditionals : Bool := false
  raising : Bool := false
  traits : Bool := false
  keywords : Bool := false
  views : Bool := false
  library : Bool := false
  comprehensions : Bool := false
  dicts : Bool := false
  comptime : Bool := false
  deriving Repr

/-- What a method of a trait does with its receiver: reads it, changes it,
or has none, when it is static. -/
inductive Receiver where
  | read
  | mutable
  | static
  deriving BEq, Repr

/-- A method of a trait: its name, what it does with its receiver, the
type of its one other parameter, `d`, its result, whether it may raise,
and whether the trait gives it a body. -/
structure MInfo where
  name : Name
  receiver : Receiver
  arg : Ty
  result : Ty
  raises : Bool
  default : Bool

/-- A trait the program declares: its name, its methods, the inherited ones
first, and the traits that a type which conforms to it meets, itself
among them. -/
structure TInfo where
  name : Name
  methods : List MInfo
  met : List Name

/-- What a type parameter's bound gives: a trait of the program, how its
values are copied, whether `print` writes them, and whether they may be
moved and destroyed, `owned`. -/
structure Bound where
  trait : Option Name
  copying : Copying
  writable : Bool
  owned : Bool

/-- A struct the program declares: its fields, how it is copied, whether it
is `@fieldwise_init` (otherwise it declares `__init__`), whether it has a
`__deinit__`, its getters `g(self) -> T`, and its setters
`s(mut self, d: T)`, each with the field of the number type `T` that it
adds `d` to. `checks` and `puts` are the getters and setters that may
raise. `methods` are the methods it has from the trait it conforms to,
those that `impls` declares and those that are the trait's defaults,
`traits` the traits of the program that it meets, and `conformances` the
traits it names beside that of its `copying`. An `archetype` stands for a
type parameter in a body, or for a trait in its defaults, and has no
fields; one that is not `owned` is neither moved nor destroyed. -/
structure SInfo where
  name : Name
  fields : List (Name × Ty)
  copying : Copying
  fieldwise : Bool
  deinit : Bool
  getters : List (Name × Name × Ty) := []
  setters : List (Name × Name × Ty) := []
  checks : List (Name × Name × Ty) := []
  puts : List (Name × Name × Ty) := []
  methods : List MInfo := []
  impls : List FunDecl := []
  traits : List Name := []
  conformances : List Name := []
  writable : Bool := false
  owned : Bool := true
  archetype : Bool := false

/-- A function the program declares: its name, parameters, result and
origin, and whether it is declared `raises`. A generic one has a bound for
each type parameter, which the parameters and the result name as a struct;
`typeArgs` are the structs for them in an instance (`Env.instances`). `values`
are the parameters in brackets that stand for a number or a `Bool`. -/
structure FInfo where
  name : Name
  params : List Param
  result : Ty
  origin : Option (List Name) := none
  raises : Bool := false
  bounds : List (Name × Bound) := []
  typeArgs : List Name := []
  values : List (Name × Ty) := []

/-- A constant of the program: its name, its type, `Int` or `Bool`, and whether
it is a number from 0 to 4 (`MojoGrimoireGen.Full.Comptime`). -/
structure Const where
  name : Name
  ty : Ty
  small : Bool

/-- What the declarations so far give: the structs, the functions that a
later function may call, the tuple types and the types of optional values
that the program uses, the structs
and tuples that its lists may hold beside numbers, the types of its
dictionaries, its traits, the constants of its file, and its features. -/
structure Env where
  structs : List SInfo := []
  tuples : List Ty := []
  optionals : List Ty := []
  elems : List Ty := []
  dicts : List Ty := []
  funs : List FInfo := []
  consts : List Const := []
  traits : List TInfo := []
  features : Features := {}

/-- More than how deep the types of the program nest: a struct may hold a
tuple of scalars and structs declared before it, and a tuple holds structs. -/
def Env.fuel (env : Env) : Nat := 2 * env.structs.length + 3

/-- The struct of the name `s`. -/
def Env.struct? (env : Env) (s : Name) : Option SInfo := env.structs.find? (·.name == s)

/-- The types whose values are folded into the checksum and printed: `Int`,
`Bool`, and the other number types and `String` as the program uses them. -/
def Env.scalars (env : Env) : List Ty :=
  [.int, .bool] ++ env.features.numbers.map .num ++ if env.features.strings then [.string, .string] else []

/-- Whether `t` is a number type, `Bool` or `String`. -/
def isScalar (t : Ty) : Bool := t.isNum || t == .bool || t == .string

/-- Whether `t` is a list type. -/
def isList : Ty → Bool
  | .list _ => true
  | _ => false

/-- The type `Span[t, _]` of a view, or `Span[mut=True, t, _]` when it is
`changing`. -/
def viewTy (t : Ty) (access : ViewAccess := .inferred) : Ty := .listIter t (.view access)

/-- Whether `t` is the type of a view. -/
def isView : Ty → Bool
  | .listIter _ (.view _) => true
  | _ => false

/-- The type of the elements that a constant index gives in a list or a view
of the type `t`, if it is one. -/
def rowTy? : Ty → Option Ty
  | .list u | .listIter u (.view _) => some u
  | _ => none

/-- The type `Tuple[t₁, …]` as the parser reads it. -/
def tupleTy (ts : List Ty) : Ty := appliedTy "Tuple" ts

/-- The types of the elements of `t`, if it is a tuple type. -/
def elemTys? : Ty → Option (List Ty)
  | .fn ps r _ => if appliedGeneric? r == some "Tuple" then some ps.types else none
  | _ => none

/-- The type `Optional[t]` as the parser reads it. -/
def optionalTy (t : Ty) : Ty := appliedTy "Optional" [t]

/-- The type of the value that a `t` may hold, if it is an `Optional`. -/
def heldTy? : Ty → Option Ty
  | .fn ps r _ => if appliedGeneric? r == some "Optional" then ps.types.head? else none
  | _ => none

/-- The type `Dict[k, u]` as the parser reads it. -/
def dictTy (k u : Ty) : Ty := appliedTy "Dict" [k, u]

/-- The types of the keys and of the values of `t`, if it is a `Dict`. -/
def pairTys? : Ty → Option (Ty × Ty)
  | .fn ps r _ => match ps.types with
    | [k, u] => if appliedGeneric? r == some "Dict" then some (k, u) else none
    | _ => none
  | _ => none

/-- The keys and the values of a list that holds them in turn. -/
def unpaired : List Expr → List Expr × List Expr
  | k :: v :: es => let (ks, vs) := unpaired es; (k :: ks, v :: vs)
  | _ => ([], [])

/-- Whether `print` writes a value of the type `t`: a scalar, a tuple of
scalars, or an `Optional` of one of these. -/
def printable (t : Ty) : Bool :=
  let whole (t : Ty) := isScalar t || (elemTys? t).any (·.all isScalar)
  whole ((heldTy? t).getD t)

/-- The more restrictive of two ways of copying. -/
def meetCopying : Copying → Copying → Copying
  | .none, _ | _, .none => .none
  | .explicit, _ | _, .explicit => .explicit
  | .implicit, .implicit => .implicit

/-- How a value of the type `t`, which holds no other, is copied: a
number, a `Bool` and a `String` implicitly, a struct as it declares. -/
def Env.ownCopying (env : Env) : Ty → Copying
  | .num _ | .bool | .string => .implicit
  | .struct s => ((env.struct? s).map (·.copying)).getD .none
  | _ => .none

/-- How a value of the type `t`, which is no tuple and no list, is copied: an
`Optional` as the value, or the elements of the tuple, that it holds. -/
def Env.partCopying (env : Env) (t : Ty) : Copying :=
  let u := (heldTy? t).getD t
  (((elemTys? u).getD [u]).map env.ownCopying).foldl meetCopying .implicit

/-- How a value of the type `t` is copied: a tuple as the least free of its
elements, a list or a dictionary explicitly when what it holds can be. -/
def Env.copying (env : Env) (t : Ty) : Copying :=
  let whole (t : Ty) := match elemTys? t with
    | some ts => (ts.map env.partCopying).foldl meetCopying .implicit
    | none => env.partCopying t
  match t with
  | .list u => meetCopying .explicit (whole u)
  | t => match pairTys? t with
    | some (_, u) => meetCopying .explicit (whole u)
    | none => whole t

/-- Whether `t` is a type parameter, or a trait in its defaults. -/
def Env.isArchetype (env : Env) : Ty → Bool
  | .struct s => (env.struct? s).any (·.archetype)
  | _ => false

/-- Whether the struct or type parameter `si` meets the bound `b`. -/
def SInfo.meets (si : SInfo) (b : Bound) : Bool :=
  b.trait.all si.traits.contains && meetCopying b.copying si.copying == b.copying &&
    (!b.writable || si.writable) && (!b.owned || si.owned)

/-- The function `fi` for each choice of structs, or type parameters in
scope, that meet its bounds; itself alone when it is not generic. -/
def Env.instances (env : Env) (fi : FInfo) : List FInfo :=
  let choices := fi.bounds.foldl (init := [[]]) fun cs (_, b) => cs.flatMap fun c =>
    (env.structs.filter (·.meets b)).map fun si => c ++ [si.name]
  choices.map fun typeArgs =>
    -- All at once, since the function it stands in may name its own alike.
    let put (t : Ty) : Ty := match ((fi.bounds.map (·.1)).zip typeArgs).find? (t == .struct ·.1) with
      | some (_, s) => .struct s
      | none => t
    { fi with params := fi.params.map fun p => { p with ty := put p.ty }, result := put fi.result, typeArgs }

end MojoGrimoireGen.Full
