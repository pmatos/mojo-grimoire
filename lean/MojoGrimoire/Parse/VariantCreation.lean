import MojoGrimoire.Parse.Initializers

/-!
Making a variant (#2059): of a value of one of its types, or of what a function
gives, with `init_with=`.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- What `T(init_with=f)` makes of the variants `t` of the types `ts`, where `r` is
`f` with its type. The function takes nothing and does not raise, and its
result goes into the variant without a move. -/
def filledVariant? (t : Ty) (ts : List Ty) (r : Expr × Option Ty) : Option Expr :=
  match r with
  | (f, some (.fn .nil u .plain)) =>
    some <| if ts.contains u then .call (overloadName (typeName t) (ts.eraseDups.findIdx (· == u) + 1)) [borrowedTransfer f]
      else otherType t
  | _ => none

/-- What the variants `t` of the types `ts` make of the inferred arguments `rs`:
a variant takes one value, whose type is the first of its types that is the
same. A variant is a value too, which another of its type cannot hold, and
what a call of a function without a result gives is no `NoneType`. -/
def variantCreation (prog : Program) (t : Ty) (ts : List Ty) (rs : List (Expr × Option Ty)) : Expr × Option Ty :=
  let unfit (_ : Unit) : Expr × Option Ty :=
    (.call (noMatchName (methodCallee (typeName t) "__init__")) (rs.map fun r => borrowedTransfer (splitKeyword r.1).2), some t)
  match rs with
  | [r] =>
    match splitKeyword r.1 with
    | (some "value", e) => made (e, r.2)
    | (some "init_with", e) => ((filledVariant? t ts (e, r.2)).map fun e => (e, some t)).getD (unfit ())
    | (some _, _) => unfit ()
    | (none, _) => made r
  | _ => unfit ()
where
  /-- The variant of the one value `r`. -/
  made (r : Expr × Option Ty) : Expr × Option Ty :=
    let nothing := r.2 == some .noneType && r.1 matches .call .. | .method ..
    if r.2 == some t || nothing then (otherType t, some t) else
    -- The type of a value is not known before the library declares its function.
    if r.2.isNone then (.list t [r.1], some t) else
    let r := match r with
      | (.list .unknown es, some u) => (.list ((materialized r.1 r.2).getD u) es, materialized r.1 r.2)
      | r => r
    (converted? prog t r).getD (otherType t, some t)

end MojoGrimoire.Parse
