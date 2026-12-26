import MojoGrimoire.Comptime.Members

/-!
Signatures that a trait or a generic function cannot have (#2057).

No method of a trait may have one, required or with a body, whatever the claim asks. A
struct that has the method may. And a reference into an argument needs a type
that lives in memory (`tests/sweep/trait-inheritance/README.md`).
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check

/-- The errors of the methods of the traits of `p` that have a `where`. They come
after those of all bodies. -/
def clausedMethods (p : Program) : List Rejection :=
  (p.structs.filter (·.trait)).flatMap fun sd => sd.methods.zipIdx.filterMap fun (fd, k) =>
    if ((signature? p (methodKey sd k)).elim [] (·.claims)).isEmpty then none
    else some ⟨sd.name, .invalidParameter fd.name⟩

/-- The errors of the signatures of `p` that return a reference into a parameter whose type may be
register-passable, as `MojoGrimoire.Check.checkOpenOrigins` finds them in a program with no
compile-time code: `Self` in a trait, or a type parameter `T` of a function. -/
def openResults (p : Program) : List Rejection :=
  let opens (names : List Name) (fd : FunDecl) : Bool := fd.originNames.any fun x =>
    fd.params.any fun q => q.name == x && (q.conv == .read || q.conv == .mutable) && names.any (q.ty == .struct ·)
  let methods := (p.structs.filter (·.trait)).flatMap fun sd =>
    (sd.methods.filter (opens ["Self", sd.name])).map fun fd => ⟨sd.name, .escapingReference fd.name⟩
  let funs := p.funs.filter fun fd => opens (((signature? p fd.name).elim [] (·.params)).map (·.name)) fd
  methods ++ funs.map fun fd => ⟨fd.name, .escapingReference fd.name⟩

end MojoGrimoire.Comptime
