import MojoGrimoire.Parse.Generics
import MojoGrimoire.Parse.TraitDefaults

/-!
The type that a type parameter with bounds stands as.
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check

/-- The type parameter `t` of the declaration `g` with the bounds `bs` as a
type of which only the bounds are known: it is made as `Defaultable` and the
initializers that its traits ask for say. -/
def boundedType (prog : Program) (g t : Name) (bs : List Name) : StructDecl :=
  let sd := Parse.archetype prog g t bs
  let names := boundNames prog (prog.structs.length + 1) bs
  let endless (fd : FunDecl) : FunDecl := { fd with body := [.whileLoop (.bool true) []] }
  -- Each method that a trait asks for, those that differ from one of another
  -- trait in the types of their parameters included.
  let shape (fd : FunDecl) := (fd.name, fd.params.map (·.ty))
  let asked := (conformedTraits prog sd).flatMap fun tr => tr.methods.map (Parse.FunDecl.renameStruct tr.name sd.name)
  let more := asked.foldl (init := sd.methods) fun ms fd => if ms.any (shape · == shape fd) then ms else ms ++ [fd]
  let (inits, methods) := more.partition (·.name == "__init__")
  let inits := inits.map endless ++ if !names.contains "Defaultable" then [] else
    [endless ⟨"__init__", [⟨.out, "self", .struct sd.name⟩], .noneType, [], none, false⟩]
  { sd with
    copying := if names.contains "TrivialRegisterPassable" then .implicit else sd.copying
    registerPassable := names.contains "TrivialRegisterPassable"
    methods := methods.map endless, required := []
    replacedInits := inits.dropLast, init := inits.getLast? }

end MojoGrimoire.Comptime
