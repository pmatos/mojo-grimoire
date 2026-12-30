import MojoGrimoire.Parse.GetterCalls
import MojoGrimoire.Check.Places
import MojoGrimoire.Parse.Range

/-!
The method of a value, named without a call (#1821).

`v.m`, where `v` has a method `m`, is no value yet: the type that is expected
could still choose what it is, as with the name of several functions
(`ambiguousName`). An argument written so has no error of its own, and what
takes it says why it does not fit.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- Whether the value of the place `p` has no error of its own that comes before
that of its member: a variable in scope, a field of one, or a call whose
arguments are such values too, or literals. -/
def soundOwner (prog : Program) (env : TyEnv) : Place → Bool
  | .var x => (env.lookup x).isSome
  | .field p _ => soundOwner prog env p
  | .deref _ (.call _ args) => args.all fun a => match a with
    | .place _ => (env.leafTy prog a).isSome
    | .str _ | .int _ | .num _ | .bool _ => true
    | _ => false
  | _ => false

/-- Whether `s` is the library's type of paths. -/
def isLibraryPath (prog : Program) (s : Name) : Bool :=
  (s == "Path" || s == "Path[]") && (findStruct prog s).any (·.methods.any (·.name == "$open"))

/-- The number of methods named `m` that a value of the type `t` has, whether a
declaration of the program's or the library's text gives them or not. -/
def methodsOf (prog : Program) (t : Ty) (m : Name) : Nat :=
  if m == "parts" && t matches .struct _ && isLibraryPath prog (typeName t) then 1 else methodsNamed prog t m

/-- The value of an inferred place, with its type. A method of a value is the
reference that `methodReference` names, which has no type. -/
def InferredPlace.value (q : InferredPlace) (prog : Program) (env : TyEnv) : Expr × Option Ty :=
  match q.place, q.ty with
  | .field p m, none =>
    match env.placeTy prog p with
    | some t =>
      let n := methodsOf prog t m
      if n == 0 || !soundOwner prog env p then (q.read, none) else (.funRef (methodReference (n == 1) t m), none)
    | none => (q.read, none)
  -- The value of an entry of a dictionary that a loop gives is of the type of the variable of one (#2505).
  | .field (.var x) _, some t =>
    if t == indexTy && env.elements.contains x && (env.lookup x).any (fun t => !isTupleTy t) then (.call heldIndexName [q.read], some heldIndexTy)
    else (q.read, q.ty)
  | _, _ => (q.read, q.ty)

end MojoGrimoire.Parse
