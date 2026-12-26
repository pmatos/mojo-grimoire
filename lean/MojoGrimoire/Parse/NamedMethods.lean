import MojoGrimoire.Parse.GenericCopies
import MojoGrimoire.Parse.MethodValues
import MojoGrimoire.Parse.PackBody

/-!
Methods that return references, by their names (#934).

`var h = S.part`, where `def part(mut self) -> ref[self.n] Int`, makes a value as the name of a
function that returns a reference does. The program then has a function that calls
the method, and `S.part` is the name of that function.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The name of the function that calls the method `m` of the struct `s`. -/
def namedMethod (s m : Name) : Name := s!"{s}__{m}__method"

/-- The methods of the program that return references and can be named, each with its struct: the only one of
its name there, with no parameters in brackets. -/
def referenceMethods (prog : Program) : List (Name × FunDecl) :=
  prog.structs.flatMap fun sd =>
    if sd.trait || (prog.generics.lookup sd.name).isSome then [] else
    (sd.methods.filter fun fd => fd.origin.isSome && sd.methods.countP (·.name == fd.name) == 1 &&
      (prog.generics.lookup (sd.name ++ "." ++ fd.name)).isNone).map ((sd.name, ·))

/-- The function `fd` with the name of the function that stands for it in place of each `S.m` for one of `ms`,
where no variable of `fd` hides `S`. -/
def withMethodNames (ms : List (Name × FunDecl)) (fd : FunDecl) : FunDecl :=
  let hidden := fd.params.map (·.name) ++ (Stmt.blockDeclared fd.body).map (·.1)
  FunDecl.mapIn id (fun
    | .place (.field (.var s) m) =>
      if !hidden.contains s && ms.any fun (o, fd) => o == s && fd.name == m then .place (.var (namedMethod s m)) else .place (.field (.var s) m)
    | e => e) fd

/-- The program `prog` with a function for each method that returns a reference and that some body names
without a call (`methodCaller`). -/
def withNamedMethods (prog : Program) : Program :=
  let ms := referenceMethods prog
  if ms.isEmpty then prog else
  let prog' := mapFuns prog (withMethodNames ms)
  let bodies := prog'.funs.map (·.body) ++ prog'.structs.flatMap fun sd =>
    sd.deinit.toList ++ (sd.replacedInits ++ sd.init.toList ++ sd.methods).map (·.body)
  let named := ms.filter fun (s, fd) => bodies.any (namedIn (namedMethod s fd.name))
  if named.isEmpty then prog else
  Program.adding prog' [] <| named.map fun (s, fd) =>
    FunDecl.mapIn (Ty.substStructs [("Self", .struct s)]) id (methodCaller s (namedMethod s fd.name) fd)

end MojoGrimoire.Parse
