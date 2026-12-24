import MojoGrimoire.Core.Program

/-!
Which methods of a struct are static (#1819). Several methods may have one
name, some of them static and some with a receiver, so a struct keeps its static
methods by names that tell the later ones of a name from the first
(`overloadName`).
-/

namespace MojoGrimoire.Core

/-- The name that tells a method named `m`, declared after those of the struct,
from the earlier ones of its name (`overloadName`). -/
def StructDecl.nextName (sd : StructDecl) (m : Name) : Name :=
  overloadName m (sd.methods.countP (·.name == m))

/-- Whether the `i`th method of the struct is static. -/
def StructDecl.staticAt (sd : StructDecl) (i : Nat) : Bool :=
  sd.methods[i]?.any fun fd =>
    let base := baseName fd.name
    sd.statics.contains (overloadName base ((sd.methods.take i).countP (baseName ·.name == base)))

end MojoGrimoire.Core
