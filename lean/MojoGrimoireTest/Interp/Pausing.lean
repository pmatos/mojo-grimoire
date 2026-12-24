import MojoGrimoire.Interp.Pausing

/-!
A computation that pauses goes on from the state that it is given, a pause
keeps the rest of the computation and its handlers, and a computation on
its own goes on by itself (#2069).
-/

namespace MojoGrimoireTest.Interp.Pausing

open MojoGrimoire.Interp

/-- Adds one to the state, pauses, and gives the state that it then finds. -/
def twoParts : Pausing String Nat Nat := do
  modify (· + 1)
  Pausing.pause
  get

/-- What `x` comes to from the state `s`, when `between` changes the state at
each pause. -/
def runWith {α : Type} (between : Nat → Nat) (x : Pausing String Nat α) (s : Nat) :
    Except String α × Nat :=
  go (x s)
where
  go : Part String Nat α → Except String α × Nat
    | .done a s => (.ok a, s)
    | .stopped e s => (.error e, s)
    | .paused s rest => go (rest (between s))

example : twoParts.run 0 = (.ok 1, 1) := rfl

example : runWith (· * 10) twoParts 3 = (.ok 40, 40) := rfl

/-- The part after a pause still has its handler. -/
example : runWith (· + 5) (tryCatch (do Pausing.pause; throw "late") fun e => do
    set ((← get) * 2); pure (e.length)) 1 = (.ok 4, 12) := rfl

/-- What follows a computation that pauses twice sees both changes. -/
example : runWith (· + 1) (do let a ← twoParts; let b ← twoParts; pure (a, b)) 0 =
    (.ok (2, 4), 4) := rfl

/-- A step that cannot pause runs as it is, and its error stops the rest. -/
def step : ExceptT String (StateM Nat) Nat := do
  if (← get) > 2 then throw "too much"
  modify (· + 1)
  get

example : Pausing.run (ε := String) (do let a ← step; Pausing.pause; let b ← step; pure (a + b)) 1 =
    (.ok 5, 3) := rfl

example : Pausing.run (ε := String) (do let _ ← step; Pausing.pause; let b ← step; pure b) 2 =
    (.error "too much", 3) := rfl

end MojoGrimoireTest.Interp.Pausing
