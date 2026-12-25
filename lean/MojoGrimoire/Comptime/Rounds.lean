import MojoGrimoire.Comptime.OpenVariables

/-!
The rounds of a `comptime for`: the values that it visits, and the loop of the
running program that stands for it.
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- The bounds of a `range` with the arguments `args`, some of them given by name,
in the order of its parameters. -/
def rangeBounds (sc : Scope) (args : List Expr) : M (List Expr) := do
  let given := args.map splitKeyword
  if given.all (·.1.isNone) then return args
  match bindLibrary (libraryFunction "range") "range" (given.map (·.1)) (given.map (·.2)) fun _ => false with
  | some (_, bounds, _) => if bounds.length ≤ 3 then return bounds else reject sc (.noMatchingInit (.struct "range"))
  | none => reject sc (.noMatchingInit (.struct "range"))

/-- The values that a `comptime for` visits, each with its type. -/
def visited (r : Reader) (sc : Scope) (e : Expr) : M (List Meaning) := do
  let sc := { sc with static := true }
  if let .call "range" args := e then
    if (sc.names.lookup "range").isNone then
      let ns ← (← rangeBounds sc args).mapM fun a => do
        match ← r.meaning sc .int a with
        | .value e _ => match (plainNorm e).int? with
          | some n => pure n
          | none => outside "a range that is no range of `Int`s"
        | _ => reject sc (.typeMismatch .int .unknown)
      let (a, b, s) ← match ns with
        | [b] => pure (0, b, 1)
        | [a, b] => pure (a, b, 1)
        | [a, b, s] => pure (a, b, s)
        | _ => reject sc (.arityMismatch "range" 3 ns.length)
      if s == 0 then return []
      let count := if s > 0 then (b - a + s - 1) / s else (a - b - s - 1) / (-s)
      return (List.range count.toNat).map fun (k : Nat) => .value (typed .int (.int (a + s * (k : Nat)))) .int
  if let some (q, .types ..) ← heldBy? r sc e then reject sc (.missingMethod (.struct (placeRoot q)) "__iter__")
  let m ← r.meaning sc .unknown e
  if let some (t, es) := heldValues? m then return es.map (.value · t)
  match m with
  | .value (.list _ es) (.list u) | .value (.list _ es) (.array u _) =>
    pure (es.map fun e => .value (typed u e) u)
  | _ => outside "a `comptime for` over anything but a range, a list or an array"

/-- The loop that stands for a `comptime for` with the bodies `rounds`, whose
counter is `k`. -/
def roundsLoop (k : Name) (rounds : List (List Stmt)) (unread : List Stmt) : List Stmt :=
  let at_ : Expr := .place (.var k)
  let body : List (Nat × List Stmt) → List Stmt := fun rs =>
    rs.foldr (init := []) fun (i, ss) rest => [.ifElse (.binary .eq at_ (.int (i + 1))) ss rest]
  if rounds.isEmpty then unread else
    [.decl k .int (some (.int 0)),
      .whileLoop (.binary .lt at_ (.int rounds.length))
        (.assign (.var k) (.binary .add at_ (.int 1)) :: body (rounds.zipIdx.map fun (ss, i) => (i, ss)))]

end MojoGrimoire.Comptime
