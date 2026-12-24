import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Tests of the functions of `std.os` on the environment and of `std.time` (#1906).
What a program prints about the environment is the compiler's output (the pinned
nightly), as `tests/sweep/system/` records it. The times are the model's own.
-/

namespace MojoGrimoireTest.Interp.SystemCalls

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- What a program that imports the names `xs` from the module `m` and whose
`main` has the body `body` does in the surroundings `system`, and what it leaves;
`none` when it is not read. -/
private def outcome (m xs : String) (body : List String) (system : System := {}) : Option (Outcome × System) :=
  match parseSubset ("\n".intercalate (s!"from {m} import {xs}" :: "def main():" :: body.map ("    " ++ ·))) with
  | .ok prog => some (runIn prog system 100000)
  | .error _ => none

/-- What such a program on the environment prints, when it finishes. -/
private def printed (body : List String) (system : System := {}) : Option (List String) :=
  match outcome "std.os" "getenv, setenv, unsetenv" body system with
  | some (.finished ls, _) => some ls
  | _ => none

-- A run finds the variables that it is given, and no others.
#guard printed ["print(getenv(\"HOME\"), getenv(\"HOME\", \"none\"))"] == some [" none"]
#guard printed ["print(getenv(\"A\"), getenv(\"B\", default=\"none\"))"] { environment := [("A", "one")] } == some ["one none"]

-- Setting, replacing and removing a variable.
#guard printed ["print(setenv(\"A\", \"1\"), getenv(\"A\"))", "print(setenv(\"A\", \"2\", False), getenv(\"A\"))",
    "print(setenv(\"A\", \"2\"), getenv(\"A\"))", "print(unsetenv(\"A\"), getenv(\"A\", \"no\"), unsetenv(\"A\"))"]
  == some ["True 1", "True 1", "True 2", "True no True"]
-- A name that no variable can have.
#guard printed ["print(setenv(\"\", \"1\"), setenv(\"A=B\", \"1\"), unsetenv(\"A=B\"), getenv(\"A=B\", \"no\"))"]
  == some ["False False False no"]
-- What a run changed is there after it.
#guard (outcome "std.os" "setenv" ["_ = setenv(\"A\", \"1\")"]).map (·.2.environment) == some [("A", "1")]

/-- What a program on the clock prints, when it finishes. -/
private def timed (body : List String) : Option (List String) :=
  match outcome "std.time" "perf_counter_ns, perf_counter, monotonic, global_perf_counter_ns, sleep" body with
  | some (.finished ls, _) => some ls
  | _ => none

-- The clock moves on at each reading, and by a wait.
#guard timed ["var a = perf_counter_ns()", "var b = monotonic()", "print(b - a, global_perf_counter_ns() - UInt64(b))"]
  == some ["1000 1000"]
#guard timed ["var a = perf_counter_ns()", "sleep(2)", "sleep(0.5)", "sleep(-3)", "print(perf_counter_ns() - a)"]
  == some ["2500001000"]
#guard timed ["print(perf_counter())"] == some ["1.0"]
-- A loop that waits for a time to pass ends.
#guard timed ["var a = perf_counter_ns()", "while perf_counter_ns() - a < 20000:", "    pass", "print(\"done\")"]
  == some ["done"]

-- The surroundings have no meaning at compile time.
#guard (outcome "std.time" "perf_counter_ns" ["comptime T = perf_counter_ns()", "print(T > 0)"]).all fun
  | (.finished _, _) => false
  | _ => true

end MojoGrimoireTest.Interp.SystemCalls
