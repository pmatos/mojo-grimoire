import MojoGrimoire.Core.Dict
import MojoGrimoire.Core.Vector
import MojoGrimoire.Parse.ListCalls
import MojoGrimoire.Parse.VectorCalls

/-!
What a program does with a set of small numbers beside calls of its methods
(#2061): it makes one from a vector of truth values, and asks whether all
numbers of a range are in it.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The number of the numbers that a set of the type `t` can hold. -/
def bitCount? (t : Ty) : Option Int := do
  let .struct s := t | none
  guard (isBitSetTy t)
  writtenLength <$> ((s.drop "BitSet[".length).dropEnd 1).toNat?

/-- The arguments in brackets of `b.test_range[value, lo=i, hi=j]()`, on a set of
the numbers below `n`: the value, the first number and the one after the last, or
what is wrong with them. -/
def rangeArguments (n : Int) (args : List (Option Name × LaneArg)) : Except Misbinding (Bool × Int × Int) := do
  let named (x : Name) (k : Int) : Int := match args.lookup (some x) with
    | some (.int k) => k
    | _ => k
  if let some x := (args.filterMap (·.1)).find? (!["bit_value", "lo", "hi"].contains ·) then throw (.unexpected x)
  let plain := args.filter (·.1.isNone)
  let given := args.countP fun (x, _) => x.isNone || x == some "bit_value"
  if given == 0 then throw (.missing "bit_value")
  if given > 1 then throw (if plain.length > 1 then .extra else .unexpected "bit_value")
  let value := match plain.head? <|> args.find? (·.1 == some "bit_value") with
    | some (_, .int k) => k != 0
    | _ => false
  pure (value, named "lo" 0, named "hi" n)

/-- The call of the method `m` of the set `p` of the type `pt` when it is
`test_range`. A range with no number, or with one that the set cannot hold, is an
error of its instantiation. A set in code for all sizes, whose own is unknown, has
any range. -/
def bitSetCall? (p : Place) (pt : Option Ty) (m : Name) (typed : Thunk (List TypedArg)) : Option (Expr × Option Ty) := do
  let n ← pt.bind bitCount?
  guard ((m.takeWhile (· != '[')).toString == "test_range")
  let args := typed.get
  let answer (e : Expr) := some (e, some Ty.bool)
  if !args.isEmpty then return ← answer (.call (misboundCallee .extra) (args.map (·.1)))
  let misfit := answer (.list (.list (literalTy 0)) [])
  -- A number is no truth value.
  if (m.drop "test_range[".length).toString.front.isDigit then return ← misfit
  let some (_, given) := laneArgs? m | misfit
  match rangeArguments n given with
  | .error why => answer (.call (misboundCallee why) [])
  | .ok (value, lo, hi) =>
    if lo < 0 || hi ≤ lo || hi > n && n < unknownLength then answer (otherType .bool)
    else answer (.method p "$range" [.bool value, .int lo, .int hi])

/-- The set that `BitSet[n](v)`, of the type `t`, or `BitSet(v)` makes of the
vector `v` of truth values, one for each number that it can hold. -/
def bitSetOf? (t : Option Ty) (args : List TypedArg) : Option (Expr × Option Ty) := do
  let [(e, some u)] := args | none
  let v ← u.vector?
  guard (v.lane == .bool && v.length > 1)
  let made := Ty.struct (appliedName "BitSet" [toString v.length])
  guard (t.all (· == made))
  pure (.call (methodCallee (typeName made) "$ofLanes") [borrowedTransfer e], some made)

end MojoGrimoire.Parse
