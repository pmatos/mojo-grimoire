import MojoGrimoire.Driver.Main

/-!
Tests of `run` and `Bench` of `std.benchmark` (#2055). The rule is checked by
the probes of `tests/sweep/benchmark/`; these are tests of what those probes
cannot show: how long a call takes in the model, and that a program which
imports some of the names keeps the others, and the clock, for itself.
-/

namespace MojoGrimoireTest.Comptime.Measuring

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp MojoGrimoire.Driver

/-- What the program `source` prints, or the class of its error. -/
private def result (source : String) : Except String (List String) :=
  match parseSubset source with
  | .error (.rejected r) => .error (CheckError.className r.error)
  | .error (.syntax e) => .error e.message
  | .error (.outside o) => .error o.message
  | .ok prog => match (runIn prog {} 100000).1 with
    | .rejected r => .error (CheckError.className r.error)
    | .finished out => .ok out
    | _ => .error "stopped"

private def prints (source : String) (out : List String) : Bool :=
  (result source).toOption == some out

private def fails (source error : String) : Bool :=
  match result source with
  | .error e => e == error
  | .ok _ => false

-- Ten calls take a thousandth of a second, besides what the clock adds.
#guard prints "from std.benchmark import run, Unit
def f():
    pass
def main() raises:
    var r = run(f, max_iters=10, min_runtime_secs=0)
    print(r.iters(), Int(r.duration(Unit.us) / 100))
" ["10 10"]

-- The program may declare a name that it does not import.
#guard prints "from std.benchmark import run
def f():
    pass
def Report() -> Int:
    return 7
def main() raises:
    print(run(f, max_iters=2, min_runtime_secs=0).iters(), Report())
" ["2 7"]

-- One that it neither imports nor declares is unknown, and so is the clock.
#guard fails "from std.benchmark import run
def main():
    print(Unit.ns)
" "unknownVariable"

#guard fails "from std.benchmark import run
def main():
    print(perf_counter_ns())
" "unknownVariable"

end MojoGrimoireTest.Comptime.Measuring
