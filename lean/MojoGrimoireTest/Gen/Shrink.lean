import Lean.Elab.Command
import MojoGrimoireGen.Scalar
import MojoGrimoireGen.Shrink
import MojoGrimoireGen.Cli
import MojoGrimoireTest.Gen.Scalar

/-!
Tests of the shrinker and of the generator's command (#500). Shrinking a
generated program of the scalar fragment, for a property, keeps it
defined, in the fragment, and with the property, and makes it no larger.
-/

namespace MojoGrimoireTest.Gen.Shrink

open MojoGrimoire.Core MojoGrimoire.Parse MojoGrimoire.Interp MojoGrimoireGen

/-- The number of lines of the program's text: its size. -/
def size (prog : Program) : Nat := (prog.print.splitOn "\n").length

/-- A property to shrink for: the program prints a line that holds `-`. -/
def printsNegative (_ : Program) : Outcome → Bool
  | .finished out => out.any (·.contains '-')
  | _ => false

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
       (Gen.Scalar.scalarMain (inferRaw q), "the shrunk program is not in the fragment"),
       (hasIt q, "the shrunk program lost the property"),
       (size q ≤ size p, "the shrunk program is larger"),
       (size q < size p || (shrinkStep printsNegative p).isNone, "nothing was shrunk")].filterMap
        fun (ok, why) => if ok then none else some why

open Lean Elab Command in
#eval show CommandElabM Unit from do
  -- Every seed at once: one core took over three minutes on them.
  let shrunk := (List.range 10).map fun seed => (seed, Task.spawn fun _ => problems seed)
  let failures := shrunk.filterMap fun (seed, found) =>
    match found.get with
    | [] => none
    | ps => some s!"seed {seed}: {", ".intercalate ps}"
  unless failures.isEmpty do
    throwError m!"shrinking breaks a property:\n" ++ "\n".intercalate failures

-- A shrunk program for a simple property is small: one `print` of a
-- negative literal, or little more.

-- The outcomes in the format of `scripts/conformance.py`.
#guard Cli.outcomeJson (.finished ["1 True", "a\"b"]) ==
  "{\n  \"outcome\": \"finished\",\n  \"stdout\": [\n    \"1 True\",\n    \"a\\\"b\"\n  ],\n  \"class\": null,\n  \"diagnostic\": null\n}\n"
#guard Cli.outcomeJson (.failed .indexOutOfBounds []) ==
  "{\n  \"outcome\": \"failed\",\n  \"stdout\": [],\n  \"class\": null,\n  \"diagnostic\": \"indexOutOfBounds\"\n}\n"
-- A result outside the subset has its own diagnostic but never
-- becomes a generated recording, even when the program round-trips.
#guard (parseRaw "def main():\n    print(7)\n    print(len(range(-1, 9223372036854775807)))").toOption.any fun p =>
  p.roundTrips && run (inferRaw p) genFuel == .outside "a range length above Int.MAX" ["7"] &&
    (defined p).isNone
#guard Cli.outcomeJson (.outside "a range length above Int.MAX" ["7"]) ==
  "{\n  \"outcome\": \"outside\",\n  \"stdout\": [\n    \"7\"\n  ],\n  \"class\": null,\n  \"diagnostic\": \"a range length above Int.MAX\"\n}\n"
#guard Cli.parseArgs ["generate", "--seed", "3", "--count", "10", "--out", "d"] matches
  some (.generate .full false false false 3 10 "d")
#guard Cli.parseArgs ["generate", "--fragment", "scalar", "--seed", "3", "--count", "10", "--out", "d"]
  matches some (.generate .scalar false false false 3 10 "d")
#guard Cli.parseArgs ["generate", "--verbose", "--fragment", "scalar", "--seed", "3", "--count", "10",
  "--out", "d"] matches some (.generate .scalar true false false 3 10 "d")
#guard Cli.parseArgs ["generate", "--rejected", "--seed", "3", "--count", "10", "--out", "d"] matches
  some (.generate .full false true false 3 10 "d")
#guard Cli.parseArgs ["generate", "--variants", "--seed", "3", "--count", "10", "--out", "d"] matches
  some (.generate .full false false true 3 10 "d")
#guard Cli.parseArgs ["generate", "--fragment", "all", "--seed", "3", "--count", "10", "--out", "d"]
  matches none
#guard Cli.parseArgs ["shrink", "f.mojo", "--out", "d"] matches some (.shrink "f.mojo" "d")
#guard Cli.parseArgs ["generate", "--seed", "x", "--count", "10", "--out", "d"] matches none

end MojoGrimoireTest.Gen.Shrink
