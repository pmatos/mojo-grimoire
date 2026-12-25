import MojoGrimoire.Interp.Eval

/-!
The threads of a run (#2069). They take turns, in an order that is an input
of the run, so that a run is still a function of the program and of its
input. A turn ends where `MojoGrimoire.Interp.Turn` says. The run ends when
`main` does, or when a thread stops it, and what the other threads have left
to do is never done.
-/

namespace MojoGrimoire.Interp

open MojoGrimoire.Core MojoGrimoire.Check

/-- A thread between two of its turns: what it has left to do, what it waits
for, and what the machine holds for it alone. `main` is one. -/
structure Thread where
  number : Nat
  rest : Machine → Part Signal Machine Result
  isMain : Bool
  wait : Option Wait
  depth : Nat
  raisedAt : Option Expr := none
  deferred : List Value := []
  /-- The number of its last error in C, which each thread has for itself. -/
  error : Int := 0

/-- Whether a thread that waits for `w` can go on. In an order that depends on a
number, the next turn can also come so late that a wait for a time is over
(`late`). -/
def Wait.over (m : Machine) (late : Bool) : Option Wait → Bool
  | none => true
  | some (.thread r) => !(m.store[r]? matches some (.bool false))
  | some (.clock time) => late || m.system.all (time ≤ ·.clock)

/-- The machine when a thread that waited for `w` goes on: the time that it
waited for has come. -/
def Wait.ended (m : Machine) : Option Wait → Machine
  | some (.clock time) => { m with system := m.system.map fun s => { s with clock := max s.clock time } }
  | _ => m

/-- The machine after a turn in which a thread of `threads` waited for a time:
the clock goes on by a step, so that the wait ends also when the others only
look whether something has happened. -/
def passTime (threads : List Thread) (m : Machine) : Machine :=
  if threads.any (·.wait matches some (.clock _)) then
    { m with system := m.system.map fun s => (s.readClock).2 }
  else m

/-- The machine at the next time that a thread waits for, if one does. -/
def nextTime (threads : List Thread) (m : Machine) : Option Machine := do
  let times := threads.filterMap fun t => match t.wait with
    | some (.clock time) => some time
    | _ => none
  let time ← times.min?
  let s ← m.system
  pure { m with system := some { s with clock := max s.clock time } }

/-- The number of the last error in C. -/
def lastError (m : Machine) : Int := (m.system.map (·.foreign.error)).getD 0

/-- Takes the thread at the position `i` of those among `threads` that can go
on, and gives it and the others. -/
def takeReady (m : Machine) (late : Bool) : Nat → List Thread → Option (Thread × List Thread)
  | _, [] => none
  | i, t :: ts =>
    let next (i : Nat) := (takeReady m late i ts).map fun (found, rest) => (found, t :: rest)
    if !Wait.over m late t.wait then next i else
      match i with
      | 0 => some (t, ts)
      | i + 1 => next i

/-- Gives the threads `threads` their turns, at most `turns` of them, until
`main` ends or a thread stops the run, in the order that surrounds the run
(`System.order`). `start` is what a new thread does, and `depth` the levels of
calls that it may take. -/
def takeTurns (start : NewThread → EvalM Result) (depth : Nat) :
    Nat → List Thread → Machine → Except Signal Result × Machine
  | 0, _, m => (.error (.error .outOfFuel), m)
  | n + 1, threads, m =>
    let order := (m.system.map (·.order)).getD .inTurn
    let late := order matches .seeded _
    let ready := threads.countP (Wait.over m late ·.wait)
    if ready == 0 then
      match nextTime threads m with
      | some m => takeTurns start depth n threads m
      | none => (.error (.outside "threads that wait for each other"), m)
    else
      let (i, order) := if ready == 1 then (0, order) else order.choose ready
      match takeReady m late i threads with
      | none => (.error (.error (.stuck "no thread can go on")), m)
      | some (t, others) =>
        let m := { m with system := m.system.map ({ · with order, foreign.error := t.error }) }
        let m := passTime others (Wait.ended m t.wait)
        let races := m.threads.races.map fun s => { s with self := t.number }
        let m := { m with threads := { m.threads with races } }
        match t.rest { m with depth := t.depth, raisedAt := t.raisedAt, deferred := t.deferred } with
        | .stopped e m => (.error e, m)
        | .done r m =>
          if t.isMain then (.ok r, m) else
            let made := m.threads.made.reverse.map new
            takeTurns start depth n (others ++ made)
              { m with threads := { others := m.threads.others - 1, races := m.threads.races } }
        | .paused m rest =>
          let made := m.threads.made.reverse.map new
          let t := { t with rest, wait := m.threads.wait, depth := m.depth, raisedAt := m.raisedAt, deferred := m.deferred, error := lastError m }
          takeTurns start depth n (others ++ made ++ [t])
            { m with threads := { others := m.threads.others, races := m.threads.races } }
where
  /-- A thread that has not run yet. -/
  new (t : NewThread) : Thread := { number := t.number, rest := start t, isMain := false, wait := none, depth }

/-- Runs `main`, which is what `x` does, and the threads that it makes. -/
def runThreads (prog : Program) (fuel : Nat) (x : EvalM Result) (m : Machine) :
    Except Signal Result × Machine :=
  takeTurns (runThread prog (callFun prog fuel · ·)) m.depth (fuel + 1)
    [{ number := 0, rest := x, isMain := true, wait := none, depth := m.depth, error := lastError m }] m

/-- A `main` that never pauses runs as if there were no turns. -/
theorem runThreads_alone (prog : Program) (fuel : Nat) (x : EvalM Result) (m : Machine)
    (raisedAt : m.raisedAt = none) (deferred : m.deferred = []) (races : m.threads.races = none)
    (alone : ∀ m' rest, x m ≠ .paused m' rest) : runThreads prog fuel x m = x.run m := by
  obtain ⟨store, output, depth, trivial, raised, dead, system, book, threads⟩ := m
  obtain ⟨others, made, wait, noted⟩ := threads
  simp only at raisedAt deferred races
  subst raisedAt deferred races
  have same : (system.map fun s => { s with order := (system.map (·.order)).getD .inTurn, foreign.error := (system.map (·.foreign.error)).getD 0 }) = system := by
    cases system <;> rfl
  simp only [runThreads, takeTurns, List.countP_cons, List.countP_nil, Wait.over, Wait.ended, passTime,
    takeReady, lastError, Option.map_none, Pausing.run]
  cases h : x _ with
  | paused m' rest => exact absurd h (alone m' rest)
  | stopped e m' => simp_all [Part.alone]
  | done r m' => simp_all [Part.alone]

end MojoGrimoire.Interp
