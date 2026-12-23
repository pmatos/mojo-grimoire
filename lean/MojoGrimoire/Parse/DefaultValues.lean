import MojoGrimoire.Parse.Outside
import MojoGrimoire.Check.TypeNames
import MojoGrimoire.Parse.Numbers
import MojoGrimoire.Parse.OptionalTypes

/-!
Default values of parameters (#1333). A parameter passed `imm` or `var`
may declare a default value, `def f(y: Int, z: Int = 5)`, and a call may
then leave out the arguments from the first parameter that has one: each
missing argument is that parameter's default value.

Mojo evaluates a default value once, when it compiles the program, and a
generic body resolves a call against its bounds, so a trait's default
value would stand for the struct's in a call through a type parameter.
The subset keeps the defaults whose value is the same either way: an
integer literal, maybe negated, for a number parameter, and `True` or
`False` for a `Bool` one, and `None` for an optional value, of a function, or of a method or initializer of
a struct. Any other default
value is outside the subset (`defaultOutside`). The program records each
function's default values under its name, `S.m` for a method of `S`
(`Program.defaults`), and inference puts them in each call that leaves
their arguments out (`defaultArgs`), so that the checks and the run see
every call with all its arguments.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- The declaration that the name `key` of `Program.defaults` names: the
function `f`, or the method or initializer `m` of the struct `S` for
`S.m`. -/
def defaultDecl (prog : Program) (key : Name) : Option FunDecl :=
  match key.splitOn "." with
  | [s, "__init__"] => (MojoGrimoire.Check.findStruct prog s).bind (·.init)
  | [s, m] => (MojoGrimoire.Check.findStruct prog s).bind (·.methods.find? (·.name == m))
  | _ => prog.funs.find? (·.name == key)

/-- The default values that a call takes for the parameters `ps`, among
those that `key` names in `Program.defaults`: none unless each of them has
one. -/
def defaultValues (prog : Program) (key : Name) (ps : List Param) : List Expr :=
  match prog.defaults.lookup key with
  | some ds =>
    (ps.mapM fun p => (ds.lookup p.name).map fun e => match MojoGrimoire.Check.heldTy? prog p.ty with
      | some u => holding p.ty u []
      | none => (given p.ty (e, none)).1).getD []
  | none => []

/-- The default values that a call of `key` with its first `n` inputs
given takes for the others: the default of each input after those `n`,
when every one of them has one, and none otherwise, which leaves the
call's arity to the checker. A method's receiver is its first input, and
an initializer's `out self` none. -/
def defaultArgs (prog : Program) (key : Name) (n : Nat) : List Expr :=
  ((defaultDecl prog key).map fun fd =>
    defaultValues prog key ((fd.params.filter (·.conv != .out)).drop n)).getD []

/-- Whether the default value `e` of a parameter of type `t` is one that
the subset keeps: an integer literal, maybe negated, of a number, or a
Boolean literal of a `Bool`, or `None` for an optional value. -/
def keptDefault (t : Ty) : Expr → Bool
  | .int _ => t.isNum
  | .unary .neg (.int _) => t == .int
  | .bool _ => t == .bool
  | .place (.var "None") => match t with
    | .fn _ r _ => appliedGeneric? r == some "Optional"
    | _ => false
  | _ => false

/-- The first default value of the program `raw` outside the subset, at
the line of the `def` of its declaration among `ds`: one that is not
`keptDefault`, or one of a trait's method. The defaults of the `i`th
declaration of a name stand under its internal name (`overloadName`). -/
def defaultOutside (raw : Program) (ds : List Declared) : Option Outside :=
  raw.defaults.findSome? fun (key, vs) =>
    let (owner, n) := match key.splitOn "." with
      | [s, m] => (some s, m)
      | _ => (none, key)
    let f := baseName n
    let i := if n == f then 0 else (n.drop (f.length + 1)).toNat?.getD 0
    let d := (ds.filter fun d => d.owner == owner && d.decl.name == f)[i]?
    let line := (d.map (·.line)).getD 0
    let trait := owner.any fun s => (MojoGrimoire.Check.findStruct raw s).any (·.trait)
    let kept := vs.all fun (x, e) =>
      d.all fun d => (d.decl.params.find? (·.name == x)).any (keptDefault ·.ty e)
    if trait then some ⟨line, "a default value in a trait's method"⟩
    else if !kept then
      some ⟨line, "a default value other than an integer literal of a number or a Boolean literal of a `Bool`, which Mojo evaluates when it compiles the program"⟩
    else none

end MojoGrimoire.Parse
