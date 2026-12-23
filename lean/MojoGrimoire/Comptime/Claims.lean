import MojoGrimoire.Comptime.Norm

/-!
What proves a claim: the condition after `where`, and each condition that is
known to hold where it stands.

Proving is comparing. A claim is true when an equal claim is known, and a
part of a known `a and b` is known. The steps are those of `not`, `and` and
`or`, the two ways to write a comparison, and for an `Int` that `n > 0` is
`n >= 1`. There is no arithmetic beyond the normal form of a value: `n > 2`
does not prove `n > 1` (`tests/sweep/comptime-params/README.md`).
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core

/-- A claim: known at once, a fact told only by its text, an order of two
values, an equality or its opposite, the opposite of a claim, or claims joined
by `and` or `or`. Among the facts known somewhere, `denied c` is a claim known
to be false. -/
inductive Claim where
  | truth (b : Bool)
  | fact (key : String)
  | order (key : String)
  | eq (a b : String)
  | ne (a b : String)
  | not (c : Claim)
  | all (cs : List Claim)
  | any (cs : List Claim)
  | denied (c : Claim)

mutual
/-- The text of a claim, which only equal claims share. -/
def Claim.text : Claim → String
  | .truth b => toString b
  | .fact k | .order k => k
  | .eq a b => s!"{a} == {b}"
  | .ne a b => s!"{a} != {b}"
  | .not c => s!"not ({c.text})"
  | .all cs => s!"all({", ".intercalate (Claim.texts cs)})"
  | .any cs => s!"any({", ".intercalate (Claim.texts cs)})"
  | .denied c => s!"denied({c.text})"

/-- The texts of claims. -/
def Claim.texts : List Claim → List String
  | [] => []
  | c :: cs => c.text :: Claim.texts cs
end

instance : BEq Claim := ⟨fun a b => a.text == b.text⟩

/-- The claims `cs` joined by `and` (`both`) or `or`: in one order, each
once, and those that are joined in the same way as one. -/
def joined (both : Bool) (cs : List Claim) : Claim :=
  let parts := cs.flatMap fun
    | .all ds => if both then ds else [.all ds]
    | .any ds => if both then [.any ds] else ds
    | c => [c]
  match (parts.eraseDups.mergeSort (·.text ≤ ·.text)) with
  | [c] => c
  | cs => if both then .all cs else .any cs

/-- The opposite of a claim. -/
def Claim.opposite : Claim → Claim
  | .truth b => .truth !b
  | .not c => c
  | .eq a b => .ne a b
  | .ne a b => .eq a b
  | c => .not c

/-- The claim that a comparison of the values `x` and `y` makes. -/
def comparisonClaim (op : BinOp) (x y : Norm) : Claim :=
  let equal (a b : String) : Claim := if a ≤ b then .eq a b else .eq b a
  let against (op : BinOp) (a : String) (n : Int) : Claim := match op with
    | .gt => .order s!"{a} >= {n + 1}"
    | .lt => .order s!"{a} <= {n - 1}"
    | .ge => .order s!"{a} >= {n}"
    | .le => .order s!"{a} <= {n}"
    | .ne => .ne a (toString n)
    | _ => .eq a (toString n)
  let turned : BinOp := match op with
    | .lt => .gt | .gt => .lt | .le => .ge | .ge => .le
    | op => op
  match x.int?, y.int? with
  | _, some n => against op x.key n
  | some n, _ => against turned y.key n
  | none, none => match op with
    | .lt => .order s!"{x.key} < {y.key}"
    | .gt => .order s!"{y.key} < {x.key}"
    | .le => .order s!"{x.key} <= {y.key}"
    | .ge => .order s!"{y.key} <= {x.key}"
    | .ne => (equal x.key y.key).opposite
    | _ => equal x.key y.key

/-- The claim that the expression `e` makes, in which `table` gives the
normal forms of the constants and parameters (`norm`). -/
def claimOf (table : Name → Option Norm) : Expr → Claim
  | .unary .not a => (claimOf table a).opposite
  | .binary op a b =>
    let whole := norm table false (.binary op a b)
    match whole.truth?, op with
    | some b, _ => .truth b
    | none, .and => joined true [claimOf table a, claimOf table b]
    | none, .or => joined false [claimOf table a, claimOf table b]
    | none, op =>
      if !Check.compares op then .fact whole.key else
      match norm table false a, norm table false b, op with
      | x, .bool v, .eq => if v then claimOf table a else if x.truth?.isSome then .fact whole.key
          else (claimOf table a).opposite
      | x, .bool v, .ne => if !v then claimOf table a else if x.truth?.isSome then .fact whole.key
          else (claimOf table a).opposite
      | x, y, op => comparisonClaim op x y
  | e =>
    let n := norm table false e
    n.truth?.elim (.fact n.key) .truth

/-- The claims known when each of `cs` holds: the parts of an `and` too, and
each part of an `or` that is denied is denied. -/
def knownClaims (cs : List Claim) : List Claim :=
  (cs.flatMap fun
    | .all ds => ds
    | .denied (.any ds) => ds.map .denied
    | c => [c]).eraseDups

/-- The texts equal to those of `xs` by the equalities among `cs`, followed
`fuel` times. -/
def equals (cs : List Claim) : Nat → List String → List String
  | 0, xs => xs
  | n + 1, xs => equals cs n <| (xs ++ cs.flatMap fun
    | .eq a b => (if xs.contains a then [b] else []) ++ if xs.contains b then [a] else []
    | _ => []).eraseDups

/-- Whether `a == b` is true or false by the equalities among `cs`. -/
def equal? (cs : List Claim) (a b : String) : Option Bool :=
  let (xs, ys) := (equals cs cs.length [a], equals cs cs.length [b])
  if xs.contains b then some true
  else if xs.any fun x => x.isInt && ys.any fun y => y.isInt && x != y then some false else none

/-- Whether two of the claims contradict each other. -/
def contradict (cs : List Claim) : Bool :=
  cs.any fun c => cs.contains c.opposite || match c with
    | .eq a b => equal? (cs.filter (· != c)) a b == some false
    | .denied c => cs.contains c
    | _ => false

/-- Whether the claim is one of several joined by `and` or `or`, or the
opposite of one. -/
def Claim.isJoined : Claim → Bool
  | .all _ | .any _ | .not (.all _) | .not (.any _) => true
  | _ => false

/-- What is known in the `else` branch of a condition that makes the claim
`c`: its opposite, or, when it is joined by `and` or `or`, only that it is
denied. -/
def Claim.otherwise (c : Claim) : Claim := if c.isJoined then .denied c else c.opposite

/-- Whether the claim is an `and` with a part that is an `or`. To deny one
tells nothing at once. -/
def Claim.holdsAny : Claim → Bool
  | .all cs => cs.any fun
    | .any _ => true
    | _ => false
  | _ => false

/-- Whether the claim `c` is true or false where the claims `known` hold,
`fuel` levels deep. The opposite of claims that are joined is proved by an
equal claim alone. That a claim is denied proves its opposite only for one
written without `not`, `!=` or an order. -/
def Claim.value? (known : List Claim) : Nat → Claim → Option Bool
  | 0, _ => none
  | n + 1, c =>
    if known.contains c then some true else
    if !c.isJoined && known.contains c.opposite then some false else
    let told : Option Bool := match c with
      | .truth b => some b
      | .all cs =>
        if contradict cs || known.any (fun | .denied (.all ds) => !(Claim.all ds).holdsAny && ds.all cs.contains | _ => false) then some false else
        let vs := cs.map (Claim.value? known n)
        if vs.contains (some false) then some false
        else if vs.all (· == some true) then some true else none
      | .any cs =>
        let vs := cs.map (Claim.value? known n)
        if vs.contains (some true) then some true
        else if vs.all (· == some false) then some false else none
      | .order _ => if known.contains (.denied (.not c)) then some true else none
      | .eq a b => equal? known a b
      | .ne a b => if known.contains (.denied (.eq a b)) then some true else none
      | .not (.order _) => none
      | .not c => if c.isJoined then none else (Claim.value? known n c).map (!·)
      | _ => none
    told <|> if known.contains (.denied c) && !c.holdsAny then some false else none

/-- What follows from each denied `and` where the claims `known` hold: when all
its parts but one are true, that one is denied, and when all are, `false` is
known. That an `or` is known does not make it true here, but a part of it
does. -/
def deniedParts (known : List Claim) : List Claim :=
  let single := known.filter fun
    | .any _ | .denied _ => false
    | _ => true
  known.flatMap fun
    | .denied (.all cs) => match cs.filter (Claim.value? single 100 · != some true) with
      | [] => [.truth false]
      | [c] => knownClaims [c.otherwise]
      | _ => []
    | _ => []

/-- Whether the claim `c` is proved or false where each of `cs` holds. Where
those contradict each other, everything is proved. -/
def proved? (cs : List Claim) (c : Claim) : Option Bool :=
  let known := knownClaims cs
  let known := known ++ deniedParts known
  let positive := known.filter fun
    | .denied _ => false
    | _ => true
  if contradict known || positive.any fun k => Claim.value? (positive.filter (· != k)) 100 k == some false then
    some true
  else Claim.value? known 100 c

end MojoGrimoire.Comptime
