import MojoGrimoire.Check.Instantiate
import MojoGrimoire.Parse.Infer

/-!
Tests of the cost of checking nested calls whose origins or operands grow
with the depth (#305): a reference to one of many variables, `same(…) + v_i`
with a variable for each level, and `same(…) + P(1)` with a temporary for
each. Doubling the depth must cost less than three times the work.

The first passes on a growing choice of places. A shared batch represents
that choice without listing all the alternatives at each level. The type
of the result, an `Int`, takes the same work at any depth.

A fourth chain keeps one origin. A mutable argument forces that origin
at every level, so empty contributions must not accumulate.

The work is counted in heartbeats, the allocations that Lean counts, which do
not depend on the load of the machine. They leave out a search that allocates
nothing, such as that of a variable by its name.
-/

namespace MojoGrimoireTest.Check.NestedOrigins

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Elab

private def main (body : List String) : String :=
  "def main():\n" ++ String.join (body.map fun l => s!"    {l}\n")

/-- `print(rd(pick(pick(v0, v1, True), v2, True)…))`, with `n` variables. -/
private def picks (n : Nat) : String :=
  "def pick(ref x: Int, ref y: Int, b: Bool) -> ref[x, y] Int:\n    if b:\n        return x\n    return y\n\n" ++
  "def rd(x: Int) -> Int:\n    return x\n\n" ++
  main ((List.range n).map (fun i => s!"var v{i} = {i}") ++
    [s!"print(rd({(List.range (n - 1)).foldl (fun e i => s!"pick({e}, v{i + 1}, True)") "v0"}))"])

/-- Every call borrows `b` mutably but returns only the location of `a`. -/
private def keeps (left : Bool) (n : Nat) : String :=
  let params := if left then "ref x: Int, mut y: Int" else "mut y: Int, ref x: Int"
  let nest := fun (e : String) (_ : Nat) => if left then s!"keep({e}, b)" else s!"keep(b, {e})"
  s!"def keep({params}) -> ref[x] Int:\n    return x\n\n" ++
  main ["var a = 1", "var b = 2",
    s!"print({(List.range n).foldl nest "a"})"]

private def adding : String :=
  "struct P(Copyable, Movable):\n    var v: Int\n    def __init__(out self, v: Int):\n        self.v = v\n" ++
  "    def __add__(self, o: P) -> P:\n        return P(self.v + o.v)\n\n" ++
  "def same(ref x: P) -> ref[x] P:\n    return x\n\n"

/-- `(same(…(same(a) + b)…) + b)`, `n` deep, where `operand` gives each `b`. -/
private def sums (operand : Nat → String) (n : Nat) : List String :=
  ["var a = P(0)", s!"var r = {(List.range n).foldl (fun e i => s!"(same({e}) + {operand i})") "a"}", "print(r.v)"]

/-- `same(…) + v_i`, with a variable for each of the `n` levels. -/
private def variables (n : Nat) : String :=
  adding ++ main ((List.range n).map (fun i => s!"var v{i} = P(1)") ++ sums (s!"v{·}") n)

/-- `same(…) + P(1)`, with a temporary for each of the `n` levels. -/
private def temporaries (n : Nat) : String := adding ++ main (sums (fun _ => "P(1)") n)

/-- The heartbeats that checking `prog` takes, which must be accepted. The last
tier reads the elaborated bodies, which are made before the first count, so
that they cost nothing here. The result is read before the second count, so
that the work happens between the two. -/
private def cost (prog : Program) : IO Nat := do
  let bodies := elabProgram prog
  let edged := edgedProgram prog
  if bodies.funs.isEmpty || edged.funs.isEmpty then throw (IO.userError "no body is elaborated")
  let start ← IO.getNumHeartbeats
  unless (checkTiers prog (.pure bodies) false (.pure edged)).isOk do
    throw (IO.userError "the program is rejected")
  let stop ← IO.getNumHeartbeats
  pure (stop - start)

private def program (source : String) : IO Program :=
  match parse source with
  | .ok prog => pure prog
  | .error _ => throw (IO.userError "the program does not parse")

/-- Fails unless checking `source (2 * n)` costs less than `limit` times what
checking `source n` does. A first, discarded count takes the one-time cost
of starting the work. -/
private def grows (name : String) (source : Nat → String) (n limit : Nat) : IO Unit := do
  let small ← program (source n)
  let large ← program (source (2 * n))
  let _ ← cost small
  let c₁ ← cost small
  let c₂ ← cost large
  unless c₂ < limit * c₁ do
    throw (IO.userError s!"{name}: depth {n} took {c₁} heartbeats, depth {2 * n} took {c₂}")

#eval do
  grows "a reference to one of many variables" picks 50 3
  grows "sums with a variable each" variables 100 3
  grows "sums with a temporary each" temporaries 100 3
  for left in [true, false] do
    grows s!"one origin beside a mutable argument (left = {left})" (keeps left) 100 3

/-- `rd(pick(pick(v0, v1, True), v2, True)…)`, with `n` variables. -/
private def picked (n : Nat) : Expr :=
  .call "rd" [(List.range (n - 1)).foldl
    (fun e i => .call "pick" [e, .place (.var s!"v{i + 1}"), .bool true]) (.place (.var "v0"))]

/-- The heartbeats that giving the type of `picked n` takes, which is `Int`. The
expression is compared first, so that it is made before the first count. -/
private def typeCost (prog : Program) (n : Nat) : IO Nat := do
  let e := picked n
  if e == .bool true then throw (IO.userError "the expression is not a call")
  let start ← IO.getNumHeartbeats
  unless exprTyAt prog (fun _ => some ⟨.int, .parts [], .reading⟩) e == some .int do
    throw (IO.userError "the type is not Int")
  let stop ← IO.getNumHeartbeats
  pure (stop - start)

#eval do
  let prog ← program (picks 3)
  let _ ← typeCost prog 10
  let c₁ ← typeCost prog 10
  let c₂ ← typeCost prog 200
  unless c₂ < 2 * c₁ do
    throw (IO.userError s!"the type of a result: depth 10 took {c₁} heartbeats, depth 200 took {c₂}")

end MojoGrimoireTest.Check.NestedOrigins
