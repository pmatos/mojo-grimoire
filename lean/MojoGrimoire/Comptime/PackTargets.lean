import MojoGrimoire.Comptime.Expression
import MojoGrimoire.Comptime.Foreign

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

/-- What the value of the name `f` has for an argument `*a` that `k` arguments come before, if its type takes a
pack, `def(*a: *Ts)`, whose types are written out (`withoutPacks`). With no types nothing is left of it. -/
def valueTarget? (sc : Scope) (f : Name) (k : Nat) : M (Option PackTarget) := do
  unless (sc.names.lookup f) matches some .dynamic do return none
  let some t ← typeOf sc (.place (.var f)) | return none
  let t := match t with
    | .struct s => match sc.names.lookup (calledPrefix ++ s) with
      | some (.type u) => u
      | _ => t
    | _ => t
  let .fn ps .. := t | return none
  let ps := ps.unraised.toList
  let slot := ps.findIdx? fun (x, _, t) => (packTyName? t).isSome || (typeFormal x).name.startsWith (typedSlot 0)
  pure (match slot, slot.bind (ps[·]?) with
    | some i, some (_, c, _) => some (⟨c, f, packTy f⟩, i)
    | _, _ => if ps.length == k then some (⟨.read, f, packTy f⟩, k) else none)

/-- The arguments `args` of the call of the name `f` with those that each `*a` stands for in its place
(`spreadPacks`). A value whose type takes a pack takes nothing else in its place. -/
def spreadArgs (r : Reader) (sc : Scope) (f : Name) (args : List Expr) : M (List Expr) := do
  let some k := args.findIdx? (· matches .call "$spread" _) |
    if let some (_, i) ← valueTarget? sc f (args.length + 1) then
      if i < args.length then reject sc .badUnpack
    return args
  if let some target ← valueTarget? sc f k then return ← spreadPacks r sc (some [some target]) args
  let g := (bracketed? (.var f)).elim f (·.1)
  -- A C function takes any arguments, and borrows them.
  let foreign := g == addressCallee || (← callsForeign sc g)
  match ← if foreign then pure (some [some (⟨.read, g, packTy g⟩, 0)]) else nameTargets g with
  | none => writtenArgs r sc args
  | targets => spreadPacks r sc targets args ((← isMade g).map Ty.struct)

end MojoGrimoire.Comptime
