import Plausible.Gen
import MojoGrimoire.Core.Program

/-!
The monad of the generators of programs (#493): Plausible's `Gen`, which
draws from a seeded random generator, with a counter for fresh names. A
generator is deterministic in its seed and its size, so a seed names a
program, and every build checks the same programs.
-/

namespace MojoGrimoireGen

open MojoGrimoire.Core

/-- A generator: Plausible's `Gen`, with the number of names it has made so
far, which keeps every name it makes fresh. -/
abbrev G := StateT Nat Plausible.Gen

/-- Runs the generator `g` from the seed `seed` at the size `size`; `none`
when it fails. -/
def runG {α : Type} (g : G α) (seed : Nat) (size : Nat := 10) : Option α :=
  let withNames : Plausible.Gen (α × Nat) := g.run 0
  match ReaderT.run (StateT.run withNames (ULift.up (mkStdGen seed))) (ULift.up size) with
  | Except.ok ((a, _), _) => some a
  | Except.error _ => none

/-- A number drawn uniformly below `n`, or `0` when `n` is `0`. -/
def below (n : Nat) : G Nat := do
  if h : 0 < n then
    let x ← (Plausible.Gen.chooseNatLt 0 n h : Plausible.Gen _)
    pure x.val
  else pure 0

/-- A number drawn uniformly from `lo` to `hi`, both included. -/
def between (lo hi : Nat) : G Nat := do pure (lo + (← below (hi + 1 - lo)))

/-- Whether an event of probability `k` in `n` happens. -/
def chance (k n : Nat) : G Bool := do pure ((← below n) < k)

/-- An element of `xs` drawn uniformly, or `default` when `xs` is empty. -/
def pick {α : Type} (xs : List α) (default : α) : G α := do
  pure (xs[← below xs.length]?.getD default)

/-- One of the generators `gs`, drawn in proportion to its weight, or
`default` when every weight is `0`. -/
def weighted {α : Type} (gs : List (Nat × G α)) (default : G α) : G α := do
  let total := (gs.map (·.1)).sum
  let rec go (k : Nat) : List (Nat × G α) → G α
    | [] => default
    | (w, g) :: rest => if k < w then g else go (k - w) rest
  go (← below total) gs

/-- A fresh name that starts with `pfx`. No name of a program that a
programmer writes need avoid it: the generators make every name. -/
def fresh (pfx : String) : G Name := do
  let n ← get
  set (n + 1)
  pure s!"{pfx}{n}"

/-- The program whose one function is `main`, with the body `body`, in
the order that the parser records. -/
def mainProgram (body : List Stmt) : Program :=
  { structs := [], funs := [⟨"main", [], .noneType, body, none, false⟩], order := [.func 0] }

end MojoGrimoireGen
