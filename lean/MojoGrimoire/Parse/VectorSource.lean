import MojoGrimoire.Check.MathTypes
import MojoGrimoire.Core.Library

/-!
The text of the functions of `std.math` and `std.bit` on vectors (#1813), in
the language itself.

Such a function gives for each lane what it gives for numbers, so its text calls
the declaration for numbers with each lane in turn. `R` stands for the type of
the result, `A0`, `A1` and so on for those of the arguments, and `G` for the
function on numbers.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The text of a function that gives, in each of its `n` lanes, what `G` gives
for that lane of its arguments, whose kinds are `ps`. The two parts of a pair
become two vectors. -/
def lanewiseSource (ps : List MathParam) (r : MathResult) (n : Nat) : String :=
  let params := ", ".intercalate ((List.range ps.length).map fun k => s!"a{k}: A{k}")
  let args := ", ".intercalate (ps.zipIdx.map fun
    | (.value _, k) => s!"a{k}"
    | (_, k) => s!"a{k}[i]")
  if r matches .pair then
    s!"def F({params}) -> R:\n    var first = A0()\n    var second = A0()\n    for i in range({n}):\n" ++
    s!"        var parts = G({args})\n        first[i] = parts[0]\n        second[i] = parts[1]\n    return (first, second)\n"
  else
    s!"def F({params}) -> R:\n    var made = R()\n    for i in range({n}):\n        made[i] = G({args})\n    return made\n"

/-- The text of the function `g` for arguments of the types `ts`, the first of
them a vector of several lanes, with what its names stand for, if it is a
function of numbers. -/
def vectorSourceOf (g : Name) (ts : List Ty) : Option (List (Name × Ty) × String) := do
  let v ← (← ts.head?).lanes?
  guard (mathOnVectors g)
  let (ps, r) ← mathShape? g
  let (numbers, _) ← mathTypes? g ⟨v.lane, 1⟩
  let (_, result) ← mathTypes? g v
  pure (("R", result) :: ("G", .struct (functionName g (numbers.map Print.tyText))) ::
    ts.zipIdx.map (fun (t, k) => (s!"A{k}", t)), lanewiseSource ps r v.length)

end MojoGrimoire.Parse
