import MojoGrimoireGen.Cli

/-!
Tests of the generator's command (#500). `MojoGrimoireSuite.Shrinking`
checks the shrinker.
-/

namespace MojoGrimoireTest.Gen.Cli

open MojoGrimoire.Core MojoGrimoire.Parse MojoGrimoire.Interp MojoGrimoireGen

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

end MojoGrimoireTest.Gen.Cli
