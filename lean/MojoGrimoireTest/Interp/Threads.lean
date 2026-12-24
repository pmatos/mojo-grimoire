import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Tests of programs with several threads (#2069): the orders of their turns, how a
run ends, and data races. The outputs that do not depend on the order are the
pinned compiler's.
-/

namespace MojoGrimoireTest.Interp.Threads

open MojoGrimoire.Core MojoGrimoire.Parse MojoGrimoire.Interp

/-- What each program starts with: how to make a thread and wait for it, and a
struct that threads share. -/
private def shared : List String :=
  ["from std.atomic import Atomic, Ordering, fence", "from std.ffi import c_int, external_call",
   "from std.time import sleep", "comptime Fn = def(Int) abi(\"C\") thin -> Int",
   "def start(f: Fn, x: Int) -> UInt64:", "    var tid = UInt64(0)",
   "    _ = external_call[\"pthread_create\", c_int](Pointer(to=tid), Int(0), f, x)", "    return tid",
   "def join(t: UInt64) -> Int:", "    var r = Int(0)",
   "    _ = external_call[\"pthread_join\", c_int](t, Pointer(to=r))", "    return r",
   "struct S:", "    var ready: Atomic[Int64]", "    var data: Int", "    var xs: List[Int]",
   "    def __init__(out self):", "        self.ready = Atomic[Int64](0)", "        self.data = 0",
   "        self.xs = [0, 0]",
   "def at(a: Int) -> Pointer[S, MutUntrackedOrigin]:",
   "    return Pointer[S, MutUntrackedOrigin](unsafe_from_address=a)"]

/-- How the program ends whose thread `w` has the body `body` and whose `main`
has the body `main`, and how many threads could have had each turn. -/
private def runIt (body main : List String) (order : ThreadOrder := .inTurn) (onRace : RaceRule := .stop) :
    Option (Outcome × System) :=
  let lines := shared ++ ["def w(x: Int) abi(\"C\") -> Int:"] ++ body.map ("    " ++ ·) ++
    ["def main():"] ++ main.map ("    " ++ ·)
  match parseSubset ("\n".intercalate lines ++ "\n") with
  | .ok prog => some (runIn prog { order, onRace } 1000000)
  | .error _ => none

/-- The orders in which the tests run what does not depend on the order. -/
private def orders : List ThreadOrder := [.inTurn, .seeded 1, .seeded 2]

private def prints (body main out : List String) : Bool :=
  orders.all fun order => (runIt body main order).any (·.1 == .finished out)

/-- Whether some order leads to a data race. -/
private def races (body main : List String) : Bool :=
  orders.any fun order => (runIt body main order).any (·.1 matches .failed (.dataRace _) _)

/-- The outputs of the program in all orders that depart from the order in turn
at most `most` times, each once. -/
private def outputs (body main : List String) (most : Nat) : List (List String) :=
  let run (skips : List (Nat × Nat)) : List String × List Nat :=
    match runIt body main (.departing skips []) with
    | some (.finished out, { order := .departing _ ready, .. }) => (out, ready)
    | _ => (["another end"], [])
  ((everyOrder run most 1000 [[]] #[]).1.toList.map (·.2)).eraseDups

/-- A `main` that shares an `S` with one thread, runs `middle` beside it, and
waits for it. -/
private def beside (middle : List String) : List String :=
  ["var s = S()", "var t = start(w, Int(Pointer(to=s)))"] ++ middle ++
  ["print(join(t), s.data, s.xs, s.ready.load())"]

private def view : List String := ["ref s = at(x)[]"]

-- # What the threads hand on

-- A thread waits for the other one, and sees what that one wrote before.
#guard prints (view ++ ["while s.ready.load() == 0:", "    pass", "return s.data + 1"])
  (beside ["s.data = 41", "s.ready.store(1)"]) ["42 41 [0, 0] 1"]
#guard prints (view ++ ["while s.ready.load[ordering=Ordering.acquire]() == 0:", "    pass", "return s.data + 1"])
  (beside ["s.data = 41", "s.ready.store[ordering=Ordering.release](1)"]) ["42 41 [0, 0] 1"]
#guard prints (view ++ ["while s.ready.load[ordering=Ordering.relaxed]() == 0:", "    pass",
    "fence[Ordering.acquire]()", "return s.data + 1"])
  (beside ["s.data = 41", "fence[Ordering.release]()", "s.ready.store[ordering=Ordering.relaxed](1)"])
  ["42 41 [0, 0] 1"]
-- The same without an order on one of the two sides.
#guard races (view ++ ["while s.ready.load[ordering=Ordering.relaxed]() == 0:", "    pass", "return s.data + 1"])
  (beside ["s.data = 41", "s.ready.store(1)"])
#guard races (view ++ ["while s.ready.load() == 0:", "    pass", "return s.data + 1"])
  (beside ["s.data = 41", "s.ready.store[ordering=Ordering.relaxed](1)"])

-- # Races

#guard races (view ++ ["s.data += 1", "return 0"]) (beside ["s.data += 1"])
#guard races (view ++ ["return s.data"]) (beside ["s.data = 1"])
#guard races (view ++ ["s.xs.append(1)", "return 0"]) (beside ["var n = len(s.xs)", "print(n)"])
-- Two reads, two elements and two fields are no race.
#guard prints (view ++ ["return s.data"]) (beside ["var d = s.data", "print(d)"]) ["0", "0 0 [0, 0] 0"]
#guard prints (view ++ ["s.xs[0] = 1", "return 0"]) (beside ["s.xs[1] = 2"]) ["0 0 [1, 2] 0"]
#guard prints (view ++ ["s.data = 1", "return 0"]) (beside ["s.xs[1] = 2"]) ["0 1 [0, 2] 0"]
-- A run can note a race and go on.
#guard (runIt (view ++ ["s.data += 5", "return 0"]) (beside ["s.data += 5"]) (onRace := .note)).any fun (o, s) =>
  o == .finished ["0 10 [0, 0] 0"] && s.errorOutput.size > 0

-- # Orders

-- A read and a write of an atomic value are two steps, so an increment can be lost.
#guard outputs (view ++ ["var v = s.ready.load()", "s.ready.store(v + 1)", "return 0"])
  (beside ["var v = s.ready.load()", "s.ready.store(v + 1)"]) 1 == [["0 0 [0, 0] 1"], ["0 0 [0, 0] 2"]]
#guard outputs (view ++ ["_ = s.ready.fetch_add(1)", "return 0"]) (beside ["_ = s.ready.fetch_add(1)"]) 1 ==
  [["0 0 [0, 0] 2"]]
-- Two lines of one thread between two of another: six orders.
#guard (outputs ["print(1)", "print(2)", "return 0"] ["var t = start(w, 0)", "print(3)", "print(4)", "_ = join(t)"] 3).length
  == 6

-- # Waiting, and the end of a run

#guard prints ["sleep(0.01)", "return 3"] ["var t = start(w, 0)", "print(join(t))"] ["3"]
-- The end of `main` cuts the other threads off.
#guard (runIt ["sleep(0.01)", "print(1)", "return 0"] ["_ = start(w, 0)", "print(2)"]).any (·.1 == .finished ["2"])
-- Each of two threads waits for the other one to end.
#guard (runIt ["return join(UInt64(x))"] ["print(join(UInt64(1)))"]).any (·.1 matches .outside ..)

end MojoGrimoireTest.Interp.Threads
