import MojoGrimoire.Check.Transfer
import MojoGrimoire.Parse.Overloads
import MojoGrimoire.Parse.Range

/-!
Transfers out of values (#2056).

`f()^`, `(a + b)^` and `f()^.x` name a value that a call or an operator gives. No
variable holds it, so there is nothing to take it from: `^` does nothing. A
constant, as in `3^` or `(1 < 2)^`, is known at compile time, and a literal in brackets
or braces lies nowhere yet, so a transfer out of either is an error.

A tuple is a value, too, as in `(1, x)^`, unless each of its elements is a place
that may change. Then it stands for those places, as the target of an assignment does,
and there is no one place to take a value from: `(x, y)^` is an error (#1594).
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- Whether the inferred `e` is a literal of a list or of a dictionary. -/
def literalOfElements : Expr → Bool
  | .list .. => true
  | .call f _ => (calleeMethod f).any (·.2.1 == literalMethod)
  | _ => false

mutual
/-- Whether the written `e` stands for places that may change: such a place, a call that
returns a reference to one, one that `^` leaves as it is (`keptByTransfer`), or a tuple of them (`TyEnv.placesInTuple`). -/
def TyEnv.standsForPlaces (prog : Program) (env : TyEnv) : Expr → Bool
  | .place (.deref _ e) => env.standsForPlaces prog e || env.mutableAt prog e
  | .place p => (env.placeTy prog p <|> elementOf p).isSome && env.mutableAt prog (.place p)
  | .transfer p => (env.placeTy prog p).any (keptByTransfer prog) && env.mutableAt prog (.place p)
  | .call f es => if f == tupleCall then env.placesInTuple prog es else env.mutableAt prog (.call f es)
  | .method p m es => env.mutableAt prog (.method p m es)
  | _ => false
where
  /-- The type of the place that `p` is an element of, such as a tuple. -/
  elementOf : Place → Option Ty
    | .index q _ => env.placeTy prog q
    | _ => none

/-- Whether each of the elements `es` of a tuple stands for places that may change. -/
def TyEnv.placesInTuple (prog : Program) (env : TyEnv) : List Expr → Bool
  | [] => true
  | e :: es => env.standsForPlaces prog e && env.placesInTuple prog es
end

/-- Whether the program writes `e` in braces, or as a tuple of places (`TyEnv.standsForPlaces`). -/
def TyEnv.placeless (prog : Program) (env : TyEnv) : Place → Bool
  | .deref _ e@(.call f _) => f == setCall || f == namedBraces || f == layoutCall || env.standsForPlaces prog e
  | _ => false

/-- Whether a transfer out of the inferred place `q` does nothing: its value is
read (`keptByTransfer`), or it is one that a call or an operator gives, which is
nowhere else (#2056). A literal of a collection is no such value (`TyEnv.placeless`), nor is what
the program writes as a constant (`constantPlace`), as `written` says. -/
def TyEnv.keepsTransferred (prog : Program) (env : TyEnv) (written : Place) (q : InferredPlace) : Bool :=
  !constantPlace written && !env.placeless prog written && !ofType && (q.ty.any (keptByTransfer prog) || match q.place with
    | .deref _ e => !literalOfElements e && !env.refResult prog e
    | _ => false)
where
  /-- Whether `q` is what a type alone gives (`TyEnv.typeMember`). -/
  ofType : Bool := match q.place with
    | .deref x e => x == typeMemberMark && constantOperand e
    | _ => false

/-- Whether the place `p` is the name of a `ref` of the program, which refers to a value and owns
none, also where the value is a fresh one that nothing else holds. -/
def TyEnv.refersToValue (env : TyEnv) : Place → Bool
  | .var x => env.localRefs.contains x && !x.startsWith "$"
  | _ => false

/-- Whether the inferred place `q` is an empty literal, or braces that give no value by themselves, `{}` or some with
names, and what they hold has no error of its own: constants and variables. -/
def TyEnv.untypedBraces (env : TyEnv) (q : InferredPlace) : Bool := match q.place, q.ty with
  | .deref _ (.list .unknown []), _ => true
  | .deref _ (.call _ es), none => es.all fun e => match (splitKeyword e).2 with
    | .place (.var x) => (env.lookup x).isSome
    | .int _ | .bool _ | .str _ | .num .. => true
    | _ => false
  | _, _ => false

/-- The transfer out of the place `written`, inferred as `q`, or the value there when
the transfer does nothing (`TyEnv.keepsTransferred`). A transfer out of braces is an error
of its own, whatever type they are for, so an empty list stands for them (`TyEnv.untypedBraces`). -/
def TyEnv.transferOf (prog : Program) (env : TyEnv) (written : Place) (q : InferredPlace) : Expr × Option Ty :=
  if env.namesMember prog written then (.transfer written, none) else
  if (env.placeless prog written || written matches .deref _ (.list _ [])) && env.untypedBraces q then
    (.transfer (.deref unownedPlace (.list .int [])), some (.list .int)) else
  if !env.keepsTransferred prog written q then
    (.transfer (if env.refersToValue written then .deref unownedPlace (.place q.place) else q.place), q.ty) else
  (if let .deref _ e := q.place then if env.refResult prog e then q.read else e else q.read, q.ty)

end MojoGrimoire.Parse
