import MojoGrimoire.Check.Env
import MojoGrimoire.Check.Operators
import MojoGrimoire.Check.Ref
import MojoGrimoire.Parse.Monad
import MojoGrimoire.Parse.SelfType

/-!
The declarations of one name: what tells them apart, when the compiler
accepts one alone, and when it rejects two as a redefinition.

The subset compares the declarations of a program before inference, on
`MojoGrimoire.Parse.Declared`: a second destructor of one signature is
found by `destructorRepeated`, and the parser marks it for the checker to
report at the struct's declaration (#419).
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- The kind of the convention `c` that tells overloads apart: the compiler
takes `imm` and `mut` as one, and `var` and `deinit` as one. -/
def overloadKind : Conv → Conv
  | .mutable => .read
  | .deinit => .owned
  | c => c

/-- The type `t` in the declaration `d`, with `Self` replaced by its struct
for a method. -/
def Declared.ty (d : Declared) (t : Ty) : Ty :=
  (d.owner.map (Ty.withSelf · t)).getD t

/-- What tells the declaration `d` from another of its name: the type, with
`Self` replaced by its struct, and the kind of convention of each of its
parameters but the `out` ones. -/
def Declared.signature (d : Declared) : List (Ty × Conv) :=
  (d.decl.params.filter (·.conv != .out)).map fun p => (d.ty p.ty, overloadKind p.conv)

/-- Whether the declarations `a` and `b` are of one name in one scope. -/
def Declared.sameName (a b : Declared) : Bool :=
  a.owner == b.owner && a.decl.name == b.decl.name

/-- Whether the first parameter of the declaration `d` is the `self` that
the compiler requires of a method of its struct: `out self` for
`__init__`; for any other method a `self` of another convention, or an
`out self` that returns nothing and is followed by a parameter of the
struct's type, which the compiler takes for its self argument. A free
function has none to check. -/
def Declared.selfValid (d : Declared) : Bool :=
  match d.owner, d.decl.params.head? with
  | none, _ => true
  | some _, none => false
  | some s, some p =>
    p.name == "self" && d.ty p.ty == .struct s &&
      (if d.decl.name == "__init__" then p.conv == .out
       else p.conv != .out ||
         (d.decl.result == .noneType &&
           (d.decl.params.tail.head?.any fun q => d.ty q.ty == .struct s) == true))

/-- Whether the compiler takes the declaration `d` of the program `prog`
alone, before it compares it with another of its name: its parameters have
distinct names; its parameters and its result have types of the program
(`MojoGrimoire.Check.validTy`), which `Self` outside a struct, `List[None]`
and a function are not; it has one `out` parameter at most, and none with
a result; a `deinit` parameter only as a method, of its struct's type; a later
`out self` only in `__init__`; a method's `self` (`selfValid`); an origin
that names parameters passed as locations (`MojoGrimoire.Check.checkOrigin`);
and an operator method's number of operands
(`MojoGrimoire.Check.operatorMisfit`). Where the checker is stricter than
the compiler here, the name keeps the checker's error, never exit 3. -/
def Declared.valid (prog : Program) (d : Declared) : Bool :=
  let ps := d.decl.params
  let r := d.decl.result
  decide (ps.map (·.name)).Nodup &&
    ps.all (MojoGrimoire.Check.validTy prog <| d.ty ·.ty) &&
    (r == .noneType || MojoGrimoire.Check.validTy prog (d.ty r)) &&
    ps.countP (·.conv == .out) ≤ 1 &&
    (r == .noneType || !ps.any (·.conv == .out)) &&
    ps.all (fun p => p.conv != .deinit || d.owner.any (d.ty p.ty == .struct ·)) &&
    (d.decl.name == "__init__" || !ps.tail.any fun p => p.conv == .out && p.name == "self") &&
    d.selfValid &&
    (MojoGrimoire.Check.checkOrigin prog d.decl (Thunk.pure false) matches .ok _) &&
    (d.owner.isNone || (MojoGrimoire.Check.operatorMisfit d.decl).isNone)

/-- Whether the destructor `d` has the shape the compiler accepts alone:
one `deinit` parameter of its struct, with `Self` replaced by it, and no
result. The parameter's name does not matter. -/
def Declared.deinitShape (d : Declared) : Bool :=
  match d.owner, d.decl.params with
  | some s, [p] => p.conv == .deinit && d.ty p.ty == .struct s && d.decl.result == .noneType
  | _, _ => false

/-- Whether the declarations `declared` hold two destructors of the struct
`s` that the compiler accepts alone, which it rejects as a redefinition,
whatever the parameter names. `__del__` is the older name of `__deinit__`. -/
def destructorRepeated (declared : List Declared) (s : Name) : Bool :=
  let ds := declared.filter fun d =>
    d.owner == some s && (d.decl.name == "__deinit__" || d.decl.name == "__del__")
  (ds.filter (·.deinitShape)).length > 1

end MojoGrimoire.Parse
