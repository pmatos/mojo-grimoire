import MojoGrimoire.Check.Transfer
import MojoGrimoire.Parse.Overloads
import MojoGrimoire.Parse.Range

/-!
Transfers out of values (#2056).

`f()^`, `(a + b)^` and `f()^.x` name a value that a call or an operator gives. No
variable holds it, so there is nothing to take it from: `^` does nothing. A
constant, as in `3^` or `(1 < 2)^`, is known at compile time, and a literal of a
list lies nowhere yet, so a transfer out of either is an error.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- Whether the inferred `e` is a literal of a list or of a dictionary. -/
def literalOfElements : Expr → Bool
  | .list .. => true
  | .call f _ => (calleeMethod f).any (·.2.1 == literalMethod)
  | _ => false

/-- Whether a transfer out of the inferred place `q` does nothing: its value is
read (`keptByTransfer`), or it is one that a call or an operator gives, which is
nowhere else (#2056). A literal of a collection is no such value, nor is what
the program writes as a constant (`constantPlace`), as `written` says. -/
def TyEnv.keepsTransferred (prog : Program) (env : TyEnv) (written : Place) (q : InferredPlace) : Bool :=
  !constantPlace written && !ofType && (q.ty.any (keptByTransfer prog) || match q.place with
    | .deref _ e => !literalOfElements e && !env.refResult prog e
    | _ => false)
where
  /-- Whether `q` is what a type alone gives (`TyEnv.typeMember`). -/
  ofType : Bool := match q.place with
    | .deref x e => x == typeMemberMark && constantOperand e
    | _ => false

/-- The transfer out of the place `written`, inferred as `q`, or the value there when
the transfer does nothing (`TyEnv.keepsTransferred`). -/
def TyEnv.transferOf (prog : Program) (env : TyEnv) (written : Place) (q : InferredPlace) : Expr × Option Ty :=
  if env.namesMember prog written then (.transfer written, none) else
  if !env.keepsTransferred prog written q then (.transfer q.place, q.ty) else
  (if let .deref _ e := q.place then if env.refResult prog e then q.read else e else q.read, q.ty)

end MojoGrimoire.Parse
