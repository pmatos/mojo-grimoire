import MojoGrimoire.Comptime.Claims

/-!
What the names of compile-time code stand for, and the scope that holds them.
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check

/-- What a name stands for where it is written.

A `value` is known: the expression `e`, of the type `t`, gives it wherever
it stands, with nothing to look up. A `later` constant is computed only when
something uses it, from the scope of its own declaration. A `family` is a
struct, a function or a constant that still needs arguments in brackets, but
for the parameters that are `bound` and those that are `closed`, which have
their default values (`tests/sweep/open-types/README.md`). A
`dynamic` name is a variable of the running program. A `handle` is
`reflect[t]`, a `question` a member of it that needs arguments, and `fieldTypes`
the list of the types of the fields of `t`. `types` are those that
`*Ts` stands for, and `pack` the `size` arguments that the parameter `p`, `*a: *Ts`,
takes. Where a declaration is checked for any number of them, `texts` holds
the indices that its text uses, and there is one type and one argument for each
(#1917).

In a function inside another, a variable that it captures is `held` at a place
of its own, and one that it does not capture is `uncaptured`. The name of a
function inside another stands for the function `g` of the program (`nested`). -/
inductive Meaning where
  | value (e : Expr) (t : Ty)
  | type (t : Ty)
  | traits (ks : List Name)
  | later (key : Name) (t : Ty) (e : Expr) (scope : List (Name × Meaning))
      (within : FunDecl) (wrap : List Stmt → List Stmt)
  | family (name : Name) (bound : List (Name × Meaning)) (closed : List Name)
  | handle (t : Ty)
  | question (t : Ty) (member : Name)
  | fieldTypes (t : Ty)
  | dynamic
  | types (name : Name) (ts : List Ty) (texts : List String)
  | pack (p : Param) (size : Nat) (texts : List String)
  | held (p : Place)
  | uncaptured
  | nested (g : Name)

/-- Whether `m` is a variable of the running program. -/
def Meaning.isVariable : Meaning → Bool
  | .dynamic | .held _ => true
  | _ => false

/-- Where an expression stands: the names in scope, innermost first; the
function around it, with a stub for its body; how the statements before it
stand around what follows them (`wrap`), which gives the types of the
variables; the statements that may run after the block, as the source has them
(`next`); whether it is itself computed at compile time (`static`), so
that it may use no variable and a constant in it needs no copy; the
claims that are known to hold there (`facts`); how many of the names
stand around the block (`around`); the declarations of the constants whose
values need this one (`finding`); and the variables that hold a text of the
compiler, a `StaticString` (`texts`). -/
structure Scope where
  names : List (Name × Meaning) := []
  within : FunDecl
  wrap : List Stmt → List Stmt := id
  next : List Stmt := []
  static : Bool := false
  /-- Whether the index around it has been read at compile time before (`computedIndex?`). -/
  reread : Bool := false
  facts : List Claim := []
  /-- The claims known before others of `facts` came, each with the number of names then. -/
  before : List (Nat × List Claim) := []
  around : Nat := 0
  finding : List Name := []
  texts : List Name := []
  /-- What the types of the program do not tell of variables (`withSeen`). -/
  seen : List (Name × Ty × List Name) := []
  /-- The variables that the blocks around declare, the last one first, each with its type and its first
  value as the source writes them. Two with one name are told apart by these. -/
  declared : List (Name × Ty × Option Expr) := []

/-- What the name `x` in a call stands for: the function of the program that a
name of a function inside another is, and otherwise `x`. -/
def Scope.real (sc : Scope) (x : Name) : Name :=
  match sc.names.lookup x with
  | some (.nested g) => g
  | _ => x

/-- The names `xs` as variables of the running program. -/
def Scope.dynamics (sc : Scope) (xs : List Name) : Scope :=
  { sc with names := xs.map (·, .dynamic) ++ sc.names }

/-- The scope with the variable `x`, which the source declares with the type `t` and the first value `e`. -/
def Scope.declares (sc : Scope) (x : Name) (t : Ty) (e : Option Expr) : Scope :=
  { sc.dynamics [x] with declared := (x, t, e) :: sc.declared }

/-- The scope after the statement `s`. -/
def Scope.after (sc : Scope) (s : Stmt) : Scope :=
  { sc with wrap := fun rest => sc.wrap (s :: rest) }

end MojoGrimoire.Comptime
