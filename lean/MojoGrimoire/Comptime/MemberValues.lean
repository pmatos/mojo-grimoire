import MojoGrimoire.Comptime.Names

/-!
What the members of a struct are where code that a type parameter stands for, or
an initializer that has to find one, uses them (#2057).
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- The type `t` in the struct `sd` of the source with what each member that it
names stands for, `Self.Z` for `Self.E` where `comptime E = Self.Z`: a parameter is
inferred from an argument of the type of a member as from one of its own. -/
def heldMembers (p : Program) (sd : StructDecl) : Nat → Ty → Ty
  | 0, t => t
  | n + 1, t =>
    let names := (Ty.structNames t).filterMap fun s => do
      let [_, x] := s.splitOn "Self." | none
      let c ← p.constants.find? fun c => c.owner == some sd.name && c.name == x && c.sig.params.isEmpty
      let u ← match ← c.value with
        | .place (.field (.var "Self") y) => some (.struct s!"Self.{y}")
        | .call "$type" [.list u []] => some u
        | _ => none
      return (s, heldMembers p sd n u)
    if names.isEmpty then t else Ty.substStructs names t

/-- What the member `k` of the type parameter `x` is where the program runs and it is
`m`: a literal is a value of the type that the trait gives the member. -/
def asPromised (r : Reader) (sc : Scope) (x k : Name) (m : Meaning) : M Meaning := do
  let st ← get
  if st.checking || x == "Self" then return m
  let (.value e t, some (.type (.struct s))) := (m, sc.names.lookup x) | return m
  if (literalType? e).isNone then return m
  let some sd ← sourceStruct? ((st.structs.lookup s).elim s (·.1)) | return m
  let names := (conformedTraits st.source sd).map (some ·.name)
  let some c := st.source.constants.find? fun c => names.contains c.owner && c.name == k && c.ty != .unknown | return m
  let u ← r.ty { names := [("Self", .type (.struct s))], within := declScope s, static := true } c.ty
  if u == t then pure m else r.meaning sc u e

end MojoGrimoire.Comptime
