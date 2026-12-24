import MojoGrimoire.Parse.Generics
import MojoGrimoire.Parse.Initializers

/-!
The initializer that `Defaultable` gives a struct (#1333).

A struct that conforms to `Defaultable`, itself or by a trait, and declares no
initializer that takes nothing gets one, as it gets a `__hash__` from
`Hashable`. It makes the fields in their order, each as `T()` of its type
does, and a construction chooses it among the struct's other initializers.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The struct `sd` with the initializer that takes nothing and makes each
field by its own type's, when it conforms to `Defaultable` and declares none
that takes nothing (#1333). It comes after the initializers written, beside the
one that `@fieldwise_init` synthesizes (`derivesInit`). A field whose type is not
`Defaultable` leaves the struct without it, which only a use of it shows
(`underivedInit?`). -/
def withDefaultInit (prog : Program) (sd : StructDecl) : StructDecl :=
  if !derivesInit prog sd || !sd.fields.all (conformsTo prog ·.2 "Defaultable") then sd
  else
    let made := sd.fields.map fun (f, t) => Stmt.assign (.field (.var "self") f) (construct t [])
    { sd with replacedInits := sd.replacedInits ++ sd.init.toList
              init := some ⟨"__init__", [⟨.out, "self", .struct sd.name⟩], .noneType, made, none, false⟩ }

/-- The program `prog` whose structs have the initializers that `Defaultable`
gives them (`withDefaultInit`). -/
def supplyDefaultInits (prog : Program) : Program :=
  { prog with structs := prog.structs.map (withDefaultInit prog) }

end MojoGrimoire.Parse
