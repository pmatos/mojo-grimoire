import MojoGrimoire.Parse.PatternTests

/-!
Which values the patterns of a `match` cover together (#1810).

Coverage tells the values of a type apart by their cases: those of `Bool`, of
a type with cases, and of a tuple or struct whose parts all have some. The
cases of a `match` cover the type when one matches everything, or when each
combination of cases has a pattern that matches it.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- A value as coverage tells it apart from others: by its case, or by those
of its parts. -/
inductive CaseValue where
  | case (c : Name)
  | parts (vs : List CaseValue)

mutual
/-- Whether a pattern that matches the values `m` matches the value `v`. -/
def Matched.covers : Matched → CaseValue → Bool
  | .all, _ => true
  | .some, _ | .within _, _ | .literal _, _ => false
  | .case c, .case d => c == d
  | .parts ps, .parts vs => Matched.coversAll ps vs
  | .parts ps, _ => !Matched.anyRefutable ps
  | .either p q, v => p.covers v || q.covers v
  | _, _ => false

/-- Whether each pattern of `ps` matches the value of `vs` in its place. -/
def Matched.coversAll : List Matched → List CaseValue → Bool
  | p :: ps, v :: vs => p.covers v && Matched.coversAll ps vs
  | _, _ => true
end

mutual
/-- Whether a pattern that matches the values `m` may match the value `v`. -/
def Matched.reaches : Matched → CaseValue → Bool
  | .case c, .case d | .within c, .case d => c == d
  | .parts ps, .parts vs => Matched.reachesAll ps vs
  | .either p q, v => p.reaches v || q.reaches v
  | _, _ => true

/-- Whether each pattern of `ps` may match the value of `vs` in its place. -/
def Matched.reachesAll : List Matched → List CaseValue → Bool
  | p :: ps, v :: vs => p.reaches v && Matched.reachesAll ps vs
  | _, _ => true
end

/-- The literals that the values `m` are equal to, if each is equal to one that
cases can share. -/
def Matched.literals? : Matched → Option (List Expr)
  | .literal e => if isShared e then Option.some [e] else none
  | .either p q => do pure ((← p.literals?) ++ (← q.literals?))
  | _ => none

/-- The number of combinations of cases that coverage looks at. -/
def coverageLimit : Nat := 1024

/-- The combinations of cases that the values of the type `t` have, if it is
`Bool`, a type with cases, or a tuple or struct built from such types alone
other than `NoneType`, and there are at most `coverageLimit` of them. `fuel`
bounds how deep it nests. -/
def caseValues? (prog : Program) : Nat → Ty → Option (List CaseValue)
  | 0, _ => none
  | fuel + 1, t =>
    let product (ts : List Ty) : Option (List CaseValue) := do
      let vss ← ts.mapM (caseValues? prog fuel)
      guard (vss.foldl (· * ·.length) 1 ≤ coverageLimit)
      pure ((vss.foldr (fun vs rest => vs.flatMap fun v => rest.map (v :: ·)) [[]]).map .parts)
    if t == .bool then some [.case "true", .case "false"]
    else if (heldTy? prog t).isSome then some [.case "some", .case "none"]
    else if let some k := casesOf? prog t then some (k.cases.map fun (c, _) => .case c)
    else match tupleTypes? prog t with
      | some ts => product ts
      | none => match t with
        | .struct s => do guard (t != noneTy); product ((← findStruct prog s).fields.map (·.2))
        | _ => none

/-- Whether patterns that match the values `ms` cover every value of the type
`t`: one matches everything, or each combination of cases has one. -/
def covered (prog : Program) (t : Ty) (ms : List Matched) : Bool :=
  ms.any (!·.refutable) || (caseValues? prog 32 t).any fun vs => vs.all fun v => ms.any (·.covers v)

/-- Whether a case that matches the values `m` can never run after others that
match the values `ms`, which cover each combination of cases that it may
match. -/
def neverMatches (prog : Program) (t : Ty) (ms : List Matched) (m : Matched) : Bool :=
  ms.any (!·.refutable) ||
    (caseValues? prog 32 t).any fun vs => vs.all fun v => !m.reaches v || ms.any (·.covers v)

/-- Whether each literal that the values `m` are equal to is one of those that
the values `ms` are. A case for `m` after others for `ms` is tested, but its
block never runs. -/
def repeatsLiterals (ms : List Matched) (m : Matched) : Bool :=
  m.literals?.any (·.all (ms.filterMap (·.literals?)).flatten.contains)

end MojoGrimoire.Parse
