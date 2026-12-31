import MojoGrimoire.Interp.ForeignMemory

/-!
The locks of C, `pthread_mutex_*` (#2086, #2510).

The first word of a lock is 1 while it is taken. The second one leads to a location
(`hide`) that says whether the lock is free, which is what a thread waits for. So a
thread that waits takes no turns, and threads of which none can go on end the run.
Unlocking hands on what the thread did, to the one that takes the lock next.
-/

namespace MojoGrimoire.Interp

open MojoGrimoire.Core

/-- What the functions of this file take. -/
def lockFunctions : List (Name × List IntKind) :=
  [("pthread_mutex_init", [.uint64, .uint64]), ("pthread_mutex_lock", [.uint64]), ("pthread_mutex_trylock", [.uint64]),
   ("pthread_mutex_unlock", [.uint64]), ("pthread_mutex_destroy", [.uint64])]

/-- Runs `x`, which uses the lock at `address`: no other thread finds it half done, so its accesses to the lock are
those of an atomic value. -/
def onLock {α : Type} (address : Nat) (x : EvalM α) : EvalM α := do
  if (← get).threads.races.isNone then return ← x
  let place ← placeAt (.array byteTy 16) address (vacant := true)
  withRaces fun s => (none, { s with atomic := some { place with path := [] } })
  let r ← x
  withRaces fun s => (none, { s with atomic := none })
  noteAccess place .atomicWrite
  pure r

/-- The location that says whether the lock at `address` is free, made at its first use. -/
def lockState (address : Nat) : EvalM Ref := do
  if let some r ← hidden? (← readWord (address + 8)) then return r
  let n ← hide (.bool true)
  writeWords (address + 8) [n]
  pure ⟨(n - 1).toNat, []⟩

/-- Takes the lock at `address`, and gives whether it was free. -/
def takeLock (address : Nat) : EvalM Bool := do
  if (← readWord address) != 0 then return false
  let state ← lockState address
  withRaces fun s => (none, s.acquire state true)
  writeWords address [1]
  writeRef state (.bool false)
  pure true

/-- Runs the function `f` of `lockFunctions` on the lock at the first of `args`. -/
def runOnLock (f : Name) (args : List Int) : EvalM ForeignResult := do
  let address := (args.headD 0).toNat
  turn
  match f with
  | "pthread_mutex_lock" =>
    if ← onLock address (takeLock address) then return given .int32 0
    if (← get).threads.others == 0 then throw (.outside "a lock that is taken already, which waits for ever")
    await (.thread (← onLock address (lockState address)).loc)
    -- The thread goes on only when the lock is free, and no other one runs before it takes it.
    if ← onLock address (takeLock address) then return given .int32 0
    throw (.outside "a lock that changes while a thread waits for it")
  | "pthread_mutex_trylock" => return given .int32 (if ← onLock address (takeLock address) then 0 else 16)
  | "pthread_mutex_unlock" => onLock address do
    let state ← lockState address
    writeWords address [0]
    writeRef state (.bool true)
    withRaces fun s => (none, s.release state true false)
    return given .int32 0
  | _ => onLock address do
    writeWords address [0, 0]
    return given .int32 0

end MojoGrimoire.Interp
