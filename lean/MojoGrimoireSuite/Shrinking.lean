import MojoGrimoireGen.Scalar
import MojoGrimoireGen.Shrink
import MojoGrimoireSuite.Properties

/-!
The property test of the shrinker (#500). Shrinking a generated program of
the scalar fragment, for a property, keeps it defined, in the fragment, and
with the property, and makes it no larger.
-/

namespace MojoGrimoireSuite.Shrinking

open MojoGrimoire.Core MojoGrimoire.Parse MojoGrimoire.Interp MojoGrimoireGen

/-- Whether the program has the property `printsNegative`. -/
def hasIt (prog : Program) : Bool := (defined prog).any (printsNegative prog)

/-- What goes wrong when the program of `seed` is shrunk for
`printsNegative`; nothing when it lacks the property to begin with. -/
def problems (seed : Nat) : List String :=
  match runG Scalar.genProgram seed with
  | none => ["the generator failed"]
  | some p =>
    if !hasIt p then [] else
      let q := shrink printsNegative p 200
      [((defined q).isSome, "the shrunk program is not defined"),
       (scalarMain (inferRaw q), "the shrunk program is not in the fragment"),
       (hasIt q, "the shrunk program lost the property"),
       (size q ≤ size p, "the shrunk program is larger"),
       (size q < size p || (shrinkStep printsNegative p).isNone, "nothing was shrunk")].filterMap
        fun (ok, why) => if ok then none else some why

/-- Checks the shrinker on fixed seeds, and fails with each one where
shrinking breaks a property. -/
def check : IO Unit := do
  let shrunk := (List.range 10).map fun seed => (seed, Task.spawn fun _ => problems seed)
  let failures := shrunk.filterMap fun (seed, found) =>
    match found.get with
    | [] => none
    | ps => some s!"seed {seed}: {", ".intercalate ps}"
  unless failures.isEmpty do
    throw (IO.userError ("shrinking breaks a property:\n" ++ "\n".intercalate failures))

end MojoGrimoireSuite.Shrinking
