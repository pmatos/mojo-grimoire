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

/-- The structs with parameters in brackets that the type or the bounds of the
parameter `p` name. -/
def structsOf (source : Program) (p : CtParam) : List Name :=
  let words (s : Name) := s.splitToList fun c => !(c.isAlphanum || c == '_')
  ((p.bounds ++ Ty.structNames p.ty).flatMap words).filter fun s => (signature? source s).any (!·.params.isEmpty)

/-- The structs that the parameters of the structs `todo` need, and those need in
turn, with `seen`, at most `fuel` of them. -/
def neededStructs (source : Program) : Nat → List Name → List Name → List Name
  | _, seen, [] => seen
  | 0, seen, _ => seen
  | fuel + 1, seen, s :: todo =>
    let next := (((signature? source s).getD {}).params.flatMap (structsOf source)).filter (!seen.contains ·)
    neededStructs source fuel (next ++ seen) (next ++ todo)

/-- A struct that the type of the parameter `p` names and whose own parameters
need that struct, so that nothing can say what it is. -/
def selfNeeding? (source : Program) (p : CtParam) : Option Name :=
  (structsOf source p).find? fun s => (neededStructs source (source.structs.length + 1) [] [s]).contains s

end MojoGrimoire.Comptime
