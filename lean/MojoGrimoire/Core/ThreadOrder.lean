/-!
The order in which the threads of a run take turns (#2069). It is an input of
the run, like the files that the program reads.
-/

namespace MojoGrimoire.Core

/-- How the next turn is given to one of the threads that can go on. They are
in a row, in which the one that had the last turn is the last, after those that
it has made. -/
inductive ThreadOrder where
  /-- To the first one, so that each has its turn. -/
  | inTurn
  /-- To one that depends on `seed`, which changes with each turn. -/
  | seeded (seed : Nat)
  /-- In turn, but for the turns that `skips` names by their number, from 0,
  where so many threads are passed over. `ready` tells for each turn that has
  been given how many threads could have had it, the last one first. -/
  | departing (skips : List (Nat × Nat)) (ready : List Nat)
  deriving DecidableEq, Repr

/-- Which of `n` threads that can go on gets the next turn, and the order of
those after it. -/
def ThreadOrder.choose (n : Nat) : ThreadOrder → Nat × ThreadOrder
  | .inTurn => (0, .inTurn)
  | .seeded seed =>
    let next := (seed * 1103515245 + 12345) % 2 ^ 31
    (next / 2 ^ 8 % n, .seeded next)
  | .departing skips ready => ((skips.lookup ready.length).getD 0 % n, .departing skips (n :: ready))

/-- The orders that depart from the order `skips` once more, later than it
does, where `ready` says how many threads could have had each turn, the last
one first. -/
def departures (skips : List (Nat × Nat)) (ready : List Nat) : List (List (Nat × Nat)) :=
  let first := (skips.map (·.1 + 1)).foldl max 0
  ((ready.reverse.zipIdx.drop first).flatMap fun (n, turn) =>
    (List.range (n - 1)).map fun skip => skips ++ [(turn, skip + 1)])

/-- The results of `run` for the order in turn and those that depart from it at
most `most` times, each with its order: `run` gives a result, and how many
threads could have had each turn, the last one first. It stops after `runs`
runs, and then says that it has not tried all. -/
def everyOrder {α : Type} (run : List (Nat × Nat) → α × List Nat) (most : Nat) :
    (runs : Nat) → (orders : List (List (Nat × Nat))) → Array (List (Nat × Nat) × α) →
      Array (List (Nat × Nat) × α) × Bool
  | _, [], found => (found, true)
  | 0, _, found => (found, false)
  | runs + 1, skips :: rest, found =>
    let (result, ready) := run skips
    let more := if skips.length < most then departures skips ready else []
    everyOrder run most runs (rest ++ more) (found.push (skips, result))

/-- What a run does when two threads race (#2069), which the language gives no
meaning. -/
inductive RaceRule where
  /-- It stops with an error of the model's own. -/
  | stop
  /-- It notes the race and goes on. -/
  | note
  deriving DecidableEq, Repr

end MojoGrimoire.Core
