import MojoGrimoire.Comptime.Parameters

/-!
What the `where` of a function proves in its own signature (#2057).

With `struct W[E: A & B]`, a result `W[T]` needs both traits of `T`. In the body of
a function they may come from anywhere. In its signature they come together:
from the bounds of `T`, or from what the `where` claims beyond them
(`tests/sweep/comptime-params/README.md`, point 8).
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- The traits `ks` and all that they inherit. -/
def withInherited (p : Program) (ks : List Name) : List Name :=
  let all := ks.flatMap (traitAndParents p)
  if all.contains "Copyable" then "Movable" :: all else all

/-- The traits that the claims `es` say the types named have, each claim on its own. -/
def claimedTraits (p : Program) : Expr → List (String × List Name)
  | .binary .and a b => claimedTraits p a ++ claimedTraits p b
  | .call "conforms_to" [t, ks] => ((traitsIn p 100 ks).map (Print.exprText 0 t, ·)).toList
  | _ => []

/-- The traits that bound what the text `a` names where the parameters `ps` are in scope:
one of them, or a member `X.E` of one, by the traits that bound `X`. -/
def boundsNamed? (p : Program) (ps : List (Name × List Name)) (a : String) : Option (List Name) :=
  match ps.lookup a with
  | some ks => some ks
  | none => do
    let parts := a.splitOn "."
    let e ← parts.getLast?
    let ks ← ps.lookup (".".intercalate parts.dropLast)
    let owners := ks.flatMap (traitAndParents p)
    let c ← p.constants.find? fun c => c.name == e && c.owner.any owners.contains
    memberBounds p c

/-- The struct that the type `t` in a signature applies to a type that lacks some of the
bounds there, though all that is known gives them. `ps` are the parameters in scope with their bounds, and
`claims` what the `where` claims of each type. -/
def splitBounds? (p : Program) (ps : List (Name × List Name)) (claims : List (String × List Name)) (t : Ty) :
    Option Name := do
  let .struct s := t | none
  let (g, [.brackets args]) ← nameParts s | none
  guard (p.structs.any (·.name == g))
  let sig ← signature? p g
  guard <| (sig.params.zip args).any fun (q, x, e) => Option.getD (dflt := false) do
    guard x.isNone
    let need ← q.bounds.mapM fun k => traitsIn p 100 (.place (.var k))
    let a := Print.exprText 0 e
    let own := withInherited p (← boundsNamed? p ps a)
    let beyond := withInherited p <| ((claims.filter (·.1 == a)).filter fun (_, ks) => !ks.all own.contains).flatMap (·.2)
    let need := need.flatten
    pure (!need.all own.contains && !need.all beyond.contains && need.all fun k => own.contains k || beyond.contains k)
  pure g

/-- Adds the error of the signature of `fd`, whose parameters in brackets are `sigs`, those of
its struct first, where `splitBounds?` finds one, and tells whether it did. -/
def refuseSplit (sigs : List (String × CtSig)) (fd : FunDecl) : M Bool := do
  let p := (← get).source
  let ps := sigs.flatMap fun (start, sig) => sig.params.filterMap fun q =>
    ((q.bounds.mapM fun k => traitsIn p 100 (.place (.var k))).map fun ks => (start ++ q.name, ks.flatten))
  let claims := sigs.flatMap fun (_, sig) => sig.claims.flatMap (claimedTraits p)
  if claims.isEmpty then return false
  let some g := (fd.params.map (·.ty) ++ [fd.result]).findSome? (splitBounds? p ps claims) | return false
  addError (.unprovenConstraint g)
  pure true

end MojoGrimoire.Comptime
