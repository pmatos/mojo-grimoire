import MojoGrimoire.Comptime.StructNeeds
import MojoGrimoire.Comptime.Match
import MojoGrimoire.Comptime.OpenTypes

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
          if preludeTraits.contains x || isFunctionTrait x || (isOpenFunction x && !isThinText x) then some (.traits [x])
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

/-- The traits that the bound `k` stands for, where it gives a constant of the file the arguments in brackets that it
has parameters for: `L[Int]` after `comptime L[R: AnyType] = def(Int) -> R` (#2504). -/
def appliedBound? (r : Reader) (sc : Scope) (k : Name) : M (Option (List Name)) := do
  let some (c, [.brackets _]) := nameParts k | return none
  if (sc.names.lookup c).isSome || !(← get).source.constants.any (fun d => d.owner.isNone && d.name == c) then return none
  match ← r.known { sc with static := true } (.var k) with
  | some (.traits ks) => pure (some ks)
  | _ => pure none

/-- The traits that bound the type parameter `p`: a bound may be a constant
that names several. -/
def boundsOf (r : Reader) (sc : Scope) (p : CtParam) : M (List Name) := do
  let parts ← p.bounds.mapM fun k => do
    match sc.names.lookup k <|> (← constantOf none "" [] k) with
    | some m => match ← force r sc m with
      | .traits ks => pure ks
      | _ => pure [k]
    | none => return (← appliedBound? r sc k).getD [k]
  parts.flatten.mapM (readTrait r sc)

/-- Whether the parameter `p`, in the scope `sc`, is a type, whose bounds are
traits, or else the type of the value that it is. -/
def paramTy (r : Reader) (sc : Scope) (p : CtParam) : M (Option Ty) := do
  if let some s := selfNeeding? (← get).source p then reject sc (.recursiveStruct s)
  let openTy? (k : Name) : M (Option Ty) := do
    if (sc.names.lookup k).isNone && !isOpenFunction k && (← sourceStruct? k).isSome then return none
    match ← r.known sc (.var k) with
    | some (.type t@(.struct x)) => pure (if ((← get).openTypes.lookup x).isSome then some t else none)
    | _ => pure none
  if p.ty != .unknown then
    if let .struct k := p.ty then if (← get).opens then if let some t ← openTy? k then return some t
    return some (← r.ty sc p.ty)
  match p.bounds with
  | [] => pure none
  | [k] =>
    if isFunctionTrait k || (isOpenFunction k && !isThinText k) then return none
    if namesLiterals (← get).source k && (sc.names.lookup k).isNone then return some (.struct k)
    if (← sourceStruct? k).any (·.trait) || preludeTraits.contains k || (← appliedBound? r sc k).isSome then return none
    match sc.names.lookup k <|> (← constantOf none "" [] k) with
    | some m => match ← force r sc m with
      | .traits _ => pure none
      | .type t => pure (some t)
      | _ => reject sc (.valueAsType k)
    | none => if isStaticType k && (← sourceStruct? k).all (fun sd => isLibraryDType sd || isLibraryLength sd) then pure (some (.struct k)) else pure (some (← r.ty sc (preludeType? k |>.getD (.struct k))))
  | _ => pure none

end MojoGrimoire.Comptime
