import MojoGrimoire.Comptime.Expression

/-!
What a call can give all the arguments for `*a: *Ts` to, as `g(*a)` does (#1917):
the declarations that the name of the call may mean, and what writes text.
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- What the declarations that a call of the name `f` may run have for an argument
`*a`, or none for `String`, which writes its arguments (`spreadPacks`). -/
def nameTargets (f : Name) : M (Option (List (Option PackTarget))) := do
  if f == "String" then return none
  let own := (← candidates f).map fun (_, fd, _) => packTarget? fd.params
  let inits := ((← sourceStruct? f).map writtenInits).getD []
  pure (some (own ++ inits.map fun fd => packTarget? (fd.params.drop 1)))

/-- The type that a call of the name `f` makes a value of, if it does: a struct, or a
type of the library. -/
def isMade (f : Name) : M (Option Name) := do
  let own := (← sourceStruct? f).isSome
  pure (if own || (← candidates f).isEmpty && f.front.isUpper then some f else none)

/-- What the methods named `m` have for an argument `*a`, or none for `write`
(`spreadPacks`). -/
def methodTargets (m : Name) : M (Option (List (Option PackTarget))) := do
  if m == "write" then return none
  pure (some ((← get).source.structs.flatMap fun sd => (sd.methods.filter (·.name == m)).map fun fd =>
    packTarget? (if sd.statics.contains m then fd.params else fd.params.drop 1)))

/-- The arguments `args` of what writes text, where `a` alone is written as a tuple
is (`packText`). -/
def writtenArgs (r : Reader) (sc : Scope) (args : List Expr) : M (List Expr) := do
  let args ← spreadPacks r sc none args
  args.mapM fun e => do
    let .place q := e | pure e
    -- An error of `q` is found where the arguments are read, in their order.
    let some m ← caught (r.known sc q) fun _ => pure none | pure e
    if let some (_, es) := heldValues? m then return packText es
    let .pack p n _ := m | pure e
    -- An argument that gives no text is the error of the whole.
    pure ((← unwritable sc (packPlaces p n)).elim (packText ((packPlaces p n).map .place)) .place)

end MojoGrimoire.Comptime
