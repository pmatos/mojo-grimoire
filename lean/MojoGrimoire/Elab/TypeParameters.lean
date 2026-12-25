import MojoGrimoire.Elab.Origins

/-!
Values of a type parameter (#1333, #1594).

A function with type parameters is one text for all types. A value whose type is a
type parameter itself, `X`, never moves by its last use there: what takes it by
value gets a copy, and the variable dies then. A value of a type built from one, such as
`List[X]`, moves as any other.

The declaration of the program that stands for a function with values of its
parameters names no type parameter. So the types of the
variables of its body carry the types that its type parameters stand for
(`bodyEnv`), which its name tells (`instanceName`) or `Program.typeArgs`.
-/

namespace MojoGrimoire.Elab

open MojoGrimoire.Core MojoGrimoire.Check

/-- The names of the types that the type parameters around the body of `fd` stand for: its own, and
those of the struct that declares it, which a method with no receiver does not name. -/
def typesGiven (prog : Program) (fd : FunDecl) : List String :=
  let owner := match (fd.params.find? (·.name == "self")).map (·.ty) with
    | some (.struct s) => some (heldStruct s)
    | some _ => none
    | none => if prog.typeArgs.isEmpty then none else
      (prog.structs.find? (·.methods.any fun m => m.name == fd.name && m == fd)).map (·.name)
  let of (key : Name) := ((prog.typeArgs.lookup key).getD []).map tyKey ++
    if isInstance prog key then ((decodeInstance key).map (·.2)).getD [] else []
  match owner with
  | some s => of (s ++ "." ++ fd.name) ++ of s
  | none => of fd.name

/-- The name under which the type whose name is `key` stands among the types of the
variables of a body when a type parameter stands for it. No variable has it. -/
def typeParameter (key : String) : Name := "$type " ++ key

/-- The types of the variables at the start of the body of `fd`, those of its
parameters, and the types that type parameters stand for there (`typeParameter`). -/
def bodyEnv (prog : Program) (fd : FunDecl) : TyEnv :=
  fd.params.map (fun prm => (prm.name, prm.ty)) ++ (typesGiven prog fd).map ((typeParameter ·, .noneType))

/-- Whether `t` is the type of a type parameter where `env` holds. -/
def ofTypeParameter (env : TyEnv) (t : Ty) : Bool := (env.lookup (typeParameter (tyKey t))).isSome

end MojoGrimoire.Elab
