import MojoGrimoire.Check.VectorCalls

/-!
The values that become vectors (#1813).

Where a vector is expected, a literal that the type of its lanes takes, and a
number of exactly that type, become the vector with that value in every lane.
An `Int` in a variable, a number of another type and a vector of another type
or length do not.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The operation on vectors `c` with the arguments `args`, and the type of
its result. -/
def vectorCall (c : VectorCall) (args : List Expr) : Expr × Option Ty :=
  (.call c.name args, (vectorSig c.name).map (·.result))

/-- The vector of the type `v` with the value of `e`, a number of the type
`t`, in every lane. -/
def filled (v : VectorTy) (t : NumTy) (e : Expr) : Expr × Option Ty :=
  vectorCall { fn := "fill", self := ⟨t, 1⟩, to := v } [e]

/-- The inferred `r` as a vector of the type `v`, when it is a literal or a
number of the type of its lanes. A float literal is none of the integers, and
a `Bool` no vector of booleans: both are violated constraints. -/
def filled? (v : VectorTy) (r : Expr × Option Ty) : Option (Expr × Option Ty) :=
  match r with
  | (.int n, _) => some (filled v v.lane (if v.lane == .int .int then .int n else .num (.ofInt v.lane n)))
  | (.num (.literal x), _) => match Number.ofLiteral? v.lane x with
    | some x => some (filled v v.lane (.num x))
    | none => (Number.ofLiteral? (.float .float64) x).map fun x => vectorCall { fn := "inexact", self := v } [.num x]
  | (e, some (.num t)) => if t == v.lane then some (filled v t e) else none
  | (e, some .bool) => if v.lane == .bool then some (vectorCall { fn := "splat", self := v } [e]) else none
  | _ => none

/-- The vector of the type `v` with the lanes `es`, or the construction of it
that fits none, where a type is wrong. A wrong number of them, and a fraction among
integers, is an error only of a program that uses the function (`vectorFault`). -/
def vectorOfLanes (v : VectorTy) (es : List (Expr × Option Ty)) : Expr × Option Ty :=
  let fraction := es.findSome? fun
    | (.num (.literal x), _) => if (Number.ofLiteral? v.lane x).isSome then none else Number.ofLiteral? (.float .float64) x
    | _ => none
  let whole := es.filter fun r => !(r.1 matches .num (.literal _))
  if let (some x, true) := (fraction, whole.all (·.2 == some (.num v.lane))) then
    vectorCall { fn := "inexact", self := v } [.num x]
  else if es.all (·.2 == some (.num v.lane)) then
    let c : VectorCall := if es.length == v.length then { fn := "lanes", self := v }
      else { fn := "list", args := [es.length], self := v }
    vectorCall c (es.map (·.1))
  else (.call (noMatchName (methodCallee v.name "__init__")) (es.map (·.1)), some v.ty)

/-- Whether an argument of the type `t`, a literal of a number when
`literal` holds, becomes a vector where the type `u` is expected. A fraction for integers and a `Bool` for
several lanes do, and `filled?` tells what is wrong with them. -/
def fillsVector (t : Option Ty) (literal : Bool) (u : Ty) : Bool :=
  u.lanes?.any fun v => literal && (v.lane != .bool || t == some .int) || t == some (.num v.lane) || t == some .bool && v.lane == .bool

end MojoGrimoire.Parse
