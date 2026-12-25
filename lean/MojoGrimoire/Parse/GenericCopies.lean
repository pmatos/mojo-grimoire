import MojoGrimoire.Check.Generics

/-!
The variables that an instance of a generic function copies and never moves
(#2057).

Generic code is settled once, before its types are known, and copies a value of a
type parameter at its last use, where the same code for a known type moves
it (`tests/sweep/generic-structs/README.md`, point 8). The declaration of a generic
function, once inferred, has the archetypes of its type parameters in the types of
its variables, so it tells which ones these are for all of its instances.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

mutual
/-- The variables that the statement declares, in a block of its own too, with
their types. -/
def Stmt.declared : Stmt → List (Name × Ty)
  | .decl x t _ => [(x, t)]
  | .ifElse _ a b => Stmt.blockDeclared a ++ Stmt.blockDeclared b
  | .whileLoop _ b => Stmt.blockDeclared b
  | _ => []

/-- The variables that the statements declare (`Stmt.declared`). -/
def Stmt.blockDeclared : List Stmt → List (Name × Ty)
  | [] => []
  | s :: rest => Stmt.declared s ++ Stmt.blockDeclared rest
end

/-- The parameters and variables of the function `fd`, and its result, whose types
are type parameters. -/
def boundedPlaces (prog : Program) (fd : FunDecl) : List Place :=
  let bounded (t : Ty) : Bool := match t with
    | .struct a => (findStruct prog a).any (·.archetype)
    | _ => false
  let vars := fd.params.map (fun p => (p.name, p.ty)) ++ Stmt.blockDeclared fd.body ++ [(resultName, fd.result)]
  ((vars.filter (bounded ·.2)).map (.var ·.1)).eraseDups

/-- The program `prog`, inferred, with the places that each instance of a generic function
copies (`Program.copied`), as its declaration has them. -/
def withGenericCopies (prog : Program) : Program :=
  if prog.generics.isEmpty then prog else
  let of (key : Name) (fd : FunDecl) : List (Name × Place) :=
    (((decodeInstance fd.name).bind fun (g, _) => genericDecl prog g).elim [] (boundedPlaces prog)).map (key, ·)
  let copied := prog.funs.flatMap (fun fd => of fd.name fd) ++
    prog.structs.flatMap fun sd => sd.methods.flatMap fun fd => of (methodCallee sd.name fd.name) fd
  { prog with copied := prog.copied ++ copied }

end MojoGrimoire.Parse
