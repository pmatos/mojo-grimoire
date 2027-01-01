import MojoGrimoire.Core.Equality

/-!
What a program declares at compile time (#1814): parameters in brackets,
claims about them, and constants.

`def f[n: Int, *, b: Bool = True](x: Int) where n > 0` declares a function
for each value of `n` and `b` for which the claim `n > 0` holds. A constant
`comptime N = e` names the value of `e`, which may be a type or a function
too, and may take parameters itself. No value of these stands in a program
that runs: each use of one is replaced by what it is
(`MojoGrimoire.Comptime`).

The compile-time forms of the statements and expressions are those of the
language at run time, under a mark that no program can write: `comptime if`
is an `if` of a marked condition, `comptime for` a loop with a marked head,
`comptime N = e` in a block the declaration of a marked name, and
`comptime assert` and `comptime (e)` are marked calls.
-/

namespace MojoGrimoire.Core

/-- How a parameter in brackets takes its argument: by position or by name,
only by name, only from the types of the arguments of the call, as many
arguments as are left, or only by position. -/
inductive CtKind where
  | either
  | keyword
  | inferred
  | variadic
  | positional
  deriving DecidableEq, Repr

/-- Whether a parameter of this kind takes an argument by its position. -/
def CtKind.byPosition (k : CtKind) : Bool := k == .either || k == .positional

/-- A parameter in brackets. After its `:` stand names joined by `&`, the
traits that a type must have or the one type of a value (`bounds`), or a
type that is no name (`ty`). -/
structure CtParam where
  kind : CtKind := .either
  name : Name
  bounds : List Name
  ty : Ty := .unknown
  default : Option Expr := none
  deriving BEq

/-- The parameters in brackets of a declaration, the claims after its
`where`, and, for a struct, the traits that it conforms to only under a
condition, `K where c`, each with that condition (#1945). -/
structure CtSig where
  params : List CtParam := []
  claims : List Expr := []
  conditions : List (Name × Expr) := []
  deriving BEq

/-- A constant, `comptime N[…]: T = e`, declared in the file or as a member
of the struct or trait `owner`, after `before` other declarations or
members. A trait may leave out the value. Several traits joined by `&` after
the `:` are its `bounds` (#2057). The constants of
`comptime a, b = e` have the name `a, b` together. -/
structure CtConst where
  owner : Option Name
  name : Name
  sig : CtSig
  ty : Ty
  value : Option Expr
  before : Nat
  bounds : List Name := []
  deriving BEq

/-- The name under which a program keeps the signature of the function or
struct `f`, or of the method `f` of `owner`, before which `earlier` others
have its name. -/
def signatureKey (owner : Option Name) (f : Name) (earlier : Nat) : Name :=
  owner.elim f (· ++ "." ++ f) ++ (if earlier == 0 then "" else s!"#{earlier}")

/-- The mark of a constant's name in the declaration that stands for it in a
block. -/
def constMark : Name := "$comptime "

/-- The callee that marks the condition of a `comptime if`. -/
def ctIfCall : Name := "$ctif"

/-- The callee that marks the values that a `comptime for` visits. -/
def ctForCall : Name := "$ctfor"

/-- The callee of `comptime assert c, m`, whose arguments are `c` and `m`. -/
def ctAssertCall : Name := "$ctassert"

/-- The callee of `comptime (e)`, whose argument is `e`. -/
def ctValueCall : Name := "$ct"

/-- The callee of `.uint32`, a member of the type that is expected where it
stands, whose argument is the name of the member. -/
def expectedMember : Name := "$expected"

/-- The callee that holds a type where a value is expected, such as
`List[Int]` in `comptime L = List[Int]`: its argument is an empty list
literal of that type. -/
def typeCall : Name := "$type"

/-- The type `t` as the value of a constant or an argument in brackets. -/
def typeValue (t : Ty) : Expr := .call typeCall [.list t []]

/-- The struct whose one value marks the initializer that makes a constant from
the values of its fields. No program can name it. -/
def madeMark : Name := "Made__"

/-- The function of number `i` that makes a constant which holds values of
structs. No value moves while it runs (`isConstantMaker`). -/
def constantMaker (i : Nat) : Name := "$constant " ++ toString i

/-- Whether `f` is a function that `constantMaker` names. -/
def isConstantMaker (f : Name) : Bool := f.startsWith "$constant "

/-- Whether the expression `e` makes the value of a constant of a struct from
its fields (`madeMark`), or of one that holds such values (`constantMaker`), also with its type before it. -/
def madeConstant : Expr → Bool
  | .list (.struct _) [e] => madeConstant e
  | .call _ (.call m [] :: _) => m == madeMark
  | .call f [] => isConstantMaker f
  | _ => false

/-- The name of the constant that a declaration in a block declares, if it
declares one. -/
def constName? (x : Name) : Option Name := (x.dropPrefix? constMark).map (·.toString)

end MojoGrimoire.Core
