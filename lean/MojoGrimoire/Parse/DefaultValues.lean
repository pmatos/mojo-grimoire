import MojoGrimoire.Parse.Outside
import MojoGrimoire.Check.TypeNames
import MojoGrimoire.Parse.Numbers
import MojoGrimoire.Parse.OptionalTypes
import MojoGrimoire.Parse.TextValues

/-!
Default values of parameters (#1333, #1689). A parameter may declare a
default value, `def f(y: Int, z: Int = 5)`, and a call may then leave out its
argument: the missing argument is the default value.

The program records each function's default values under its name, `S.m` for
a method of `S` (`Program.defaults`), and inference puts them in each call that
leaves their arguments out (`defaultArgs`), so that the checks and the run see
every call with all its arguments.

A default value is a constant of the program that is computed when it is
compiled. One that is no literal is computed by the pass for compile-time
code, which leaves the expression of its value in its place
(`MojoGrimoire.Comptime.copyDefaults`).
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
      | none => match p.ty, e with
        | .string, .str s => .call "String" [.str s]
        | .struct "NoneType[]", .place (.var "None") => .call noneTypeName [.call noneCall []]
        | t, .str s => ((givenText t (.str s, some (.str s))).map (·.1)).getD (.str s)
        | t, e => (given t (e, none)).1).getD []
  | none => []

/-- The default values that a call of `key` with its first `n` inputs
given takes for the others: the default of each input after those `n`,
when every one of them has one, and none otherwise, which leaves the
call's arity to the checker. A method's receiver is its first input, and
an initializer's `out self` none. -/
def defaultArgs (prog : Program) (key : Name) (n : Nat) : List Expr :=
  ((defaultDecl prog key).map fun fd =>
    defaultValues prog key ((fd.params.filter (·.conv != .out)).drop n)).getD []

/-- Whether the default value `e` of a parameter of the type `t` is a literal
that gives a value of this type with nothing to compute: a number, maybe
negated, a Boolean literal of a `Bool`, a string literal of a `String` or of a
view of a text, or `None` for an optional value or a `NoneType`. -/
def literalDefault (t : Ty) : Expr → Bool
  | .int _ => t.isNum
  | .unary .neg (.int _) => t == .int
  | .bool _ => t == .bool
  | .str _ => t == .string || t == .struct "StaticString" || t == staticText || isTextSpan t
  | .place (.var "None") => match t with
    | .fn _ r _ => appliedGeneric? r == some "Optional"
    | .struct s => s == "NoneType" || s == noneTypeName
    | _ => false
  | _ => false

/-- The parameters of the declaration that the name `key` of
`Program.defaults` names, and whether it is a method of a trait. The `i`th
declaration of a name has an internal name (`overloadName`). -/
def defaultParams (prog : Program) (key : Name) : List Param × Bool :=
  let nth (fds : List FunDecl) (n : Name) : List Param :=
    let f := baseName n
    let i := if n == f then 0 else (n.drop (f.length + 1)).toNat?.getD 0
    (((fds.filter (·.name == f))[i]?).map (·.params)).getD []
  match key.splitOn "." with
  | [s, m] => match MojoGrimoire.Check.findStruct prog s with
    | some sd => (nth (sd.replacedInits ++ sd.init.toList ++ sd.methods) m, sd.trait)
    | none => ([], false)
  | _ => (nth prog.funs key, false)

/-- Whether the default values `ds` of the declaration `key` of the program
`raw` must be computed when it is compiled: one is no literal
(`literalDefault`), or it is a trait's, which only a call through a type
parameter uses. -/
def computedDefault (raw : Program) : Name × List (Name × Expr) → Bool
  | (key, ds) =>
    let (ps, trait) := defaultParams raw key
    trait || !ds.all fun (x, e) => (ps.find? (·.name == x)).any (literalDefault ·.ty e)

/-- The line of the `def`, among those of `ds`, of the first declaration of
the program `raw` with a default value that must be computed
(`computedDefault`). -/
def computedDefaultLine (raw : Program) (ds : List Declared) : Option Nat :=
  (raw.defaults.find? (computedDefault raw)).map fun (key, _) =>
    let (owner, n) := match key.splitOn "." with
      | [s, m] => (some s, m)
      | _ => (none, key)
    let f := baseName n
    let i := if n == f then 0 else (n.drop (f.length + 1)).toNat?.getD 0
    (((ds.filter fun d => d.owner == owner && d.decl.name == f)[i]?).map (·.line)).getD 1

end MojoGrimoire.Parse
