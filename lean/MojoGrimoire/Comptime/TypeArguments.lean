import MojoGrimoire.Comptime.Grant
import MojoGrimoire.Comptime.Match

/-!
The arguments in brackets that are types or traits.
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- Whether an expression of compile-time code is a type or a trait. -/
def typeOrTraits? (r : Reader) (sc : Scope) (e : Expr) : M (Option Meaning) := do
  let imported := (← get).source.imported
  let known (p : Place) := do
    match ← r.known sc p with
    | some m@(.type _) | some m@(.traits _) => pure (some m)
    | some _ => pure none
    | none => match p with
      | .var x =>
        -- `IntLiteral` leaves its parameter open.
        if namesLiterals (← get).source x then reject sc (.invalidType (.struct x))
        pure <| (preludeType? x).map .type <|>
          if preludeTraits.contains x then some (.traits [x])
          else if x == defaultHasher && imported.contains x then some (.type (.struct hasherName)) else none
      | .index (.var "List") (.list t []) => if t == .struct "_" then pure none else some <$> .type <$> r.ty sc t
      | _ => pure none
  match e with
  | .place p => match p with
    | .var x => match VectorTy.ofName? x with
      | some v => pure (some (.type v.ty))
      | none => known p
    | _ => known p
  | .binary .bitAnd a b => do
    let some (.traits ks) ← typeOrTraits? r sc a | pure none
    let .traits ls ← r.meaning sc .unknown b
      | reject sc (.missingMethod (.struct s!"AnyTrait[{" & ".intercalate ks}]") "__and__")
    pure (some (.traits (ks ++ ls)))
  | .call "$type" [.list t []] => if (openApplied? t).isSome then pure none else some <$> .type <$> r.ty sc t
  | _ => pure none

/-- The traits that bound the type parameter `p`: a bound may be a constant
that names several. -/
def boundsOf (r : Reader) (sc : Scope) (p : CtParam) : M (List Name) := do
  let parts ← p.bounds.mapM fun k => do
    match sc.names.lookup k <|> (← constantOf none "" [] k) with
    | some m => match ← force r sc m with
      | .traits ks => pure ks
      | _ => pure [k]
    | none => pure [k]
  parts.flatten.mapM (readTrait r sc)

end MojoGrimoire.Comptime
