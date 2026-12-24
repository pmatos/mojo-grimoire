import MojoGrimoire.Check.Env
import MojoGrimoire.Check.Operators
import MojoGrimoire.Check.Ref
import MojoGrimoire.Parse.Monad
import MojoGrimoire.Parse.SelfType

/-!
The declarations of one name: what tells them apart, when the compiler
accepts one alone, and when it rejects two as a redefinition.

The subset compares the declarations of a program before inference, on
`MojoGrimoire.Parse.Declared`, to tell the overloads the compiler takes
from a redefinition it rejects.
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
parameters but the `out` ones, and the name of each that only its name
gives an argument (#1740), and which takes any number of them (#1917). -/
def Declared.signature (d : Declared) : List (Ty × Conv × Option Name) :=
  (d.decl.params.zipIdx.filter (·.1.conv != .out)).map fun (p, i) =>
    (d.ty p.ty, overloadKind p.conv,
      if d.markers.keywordOnly i then some p.name else if isPack p.name then some "*" else (keywordsOf? p.name).map fun _ => keywordsMark)

/-- Whether the declarations `a` and `b` are of one name in one scope. -/
def Declared.sameName (a b : Declared) : Bool :=
  a.owner == b.owner && a.decl.name == b.decl.name

/-- Whether the declaration has the required receiver. A free function
has none. An initializer still requires `out self`. The first input of an
ordinary method has the struct's type even when a result precedes it,
and the receiver's name does not distinguish overloads. -/
def Declared.selfValid (d : Declared) : Bool :=
  match d.owner, d.decl.params.head? with
  | none, _ => true
  | some _, none => false
  | some s, some p =>
    if d.decl.name == "__init__" then
      p.conv == .out && p.name == "self" && isOwn s (d.ty p.ty)
    else if p.conv == .out then
      (p.name != "self" || isOwn s (d.ty p.ty)) && d.decl.result == .noneType &&
        d.decl.params.tail.head?.any (fun q => d.ty q.ty == .struct s)
    else isOwn s (d.ty p.ty)

/-- Whether `d` declares a static method, which has no receiver, or a method
beside one of the same name. -/
def Declared.static (prog : Program) (d : Declared) : Bool :=
  (d.owner.bind (MojoGrimoire.Check.findStruct prog)).any (·.statics.contains d.decl.name)

/-- Whether the compiler takes the declaration `d` of the program `prog`
alone, before it compares it with another of its name: its parameters have
distinct names; its parameters and its result have types of the program
(`MojoGrimoire.Check.validTy`), which `Self` outside a struct, `List[None]`
and a function are not; it has one `out` parameter at most, and none with
a result; a `deinit` parameter only as a method, of its struct's type; a later
`out self` only in `__init__`; a method's receiver (`selfValid`),
unless the method is static; an origin
that names parameters passed as locations (`MojoGrimoire.Check.checkOrigin`);
and an operator method's operand count and result requirement
(`MojoGrimoire.Check.operatorMisfit`). Where the checker is stricter than
the compiler here, the name keeps the checker's error, never exit 3. -/
def Declared.valid (prog : Program) (d : Declared) : Bool :=
  let ps := d.decl.params
  let r := d.decl.result
  decide (ps.map (·.name)).Nodup &&
    ps.all (fun p => MojoGrimoire.Check.validParam prog { p with ty := d.ty p.ty }) &&
    (r == .noneType || MojoGrimoire.Check.validTy prog (d.ty r)) &&
    ps.countP (·.conv == .out) ≤ 1 &&
    (r == .noneType || !ps.any (·.conv == .out)) &&
    ps.all (fun p => p.conv != .deinit || d.owner.any (d.ty p.ty == .struct ·)) &&
    (d.decl.name == "__init__" || !ps.tail.any fun p => p.conv == .out && p.name == "self") &&
    (d.static prog || d.selfValid) &&
    (MojoGrimoire.Check.checkOrigin prog d.decl (Thunk.pure false) matches .ok _) &&
    (d.owner.isNone || (MojoGrimoire.Check.operatorMisfit d.decl).isNone)

end MojoGrimoire.Parse
