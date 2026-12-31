import MojoGrimoire.Interp.ForeignMemory

/-!
The locks of C, `pthread_mutex_*` (#2086, #2510).

A lock is 40 bytes of the program, and all that is known of it is there, in numbers of four
bytes, as the C library of Linux has them. So a program that copies, clears or reads a lock finds
what the compiled one finds. A thread that waits for a lock takes no turns, and threads of
which none can go on end the run. Freeing a lock hands on what the thread did, to the one that
takes it next.
-/

namespace MojoGrimoire.Interp

open MojoGrimoire.Core

/-- What the functions of this file take. -/
def lockFunctions : List (Name × List IntKind) :=
  [("pthread_mutex_init", [.uint64, .uint64]), ("pthread_mutex_lock", [.uint64]), ("pthread_mutex_trylock", [.uint64]),
   ("pthread_mutex_unlock", [.uint64]), ("pthread_mutex_destroy", [.uint64])]

/-- The numbers of a lock, in their order. `taken` is 0 while the lock is free, and 2 when a thread has waited for
it. `users` counts the owners. The rest of the 40 bytes is not used. -/
structure LockState where
  taken : Int
  /-- How often its owner has taken a lock of the kind 1. -/
  depth : Int
  owner : Int
  users : Int
  /-- 0 for an ordinary lock, 1 for one that its owner can take again, 2 for one that finds the errors of its owner,
  3 for one whose waiters look a few times first, and -1 for one that was destroyed. -/
  kind : Int

namespace LockState

/-- Whether the lock has a kind that can be taken. -/
def valid (l : LockState) : Bool := 0 ≤ l.kind && l.kind ≤ 3

/-- The thread `self` asks for the lock: the number that it gets and the lock then, or none when it has to wait. With
`tries` it does not wait. `mark` is what `taken` becomes. -/
def ask (l : LockState) (self : Int) (tries : Bool) (mark : Int) : Option (Int × LockState) :=
  if !l.valid then some (22, l)
  else if l.taken == 0 then
    some (0, { l with taken := mark, owner := self, users := l.users + 1, depth := if l.kind == 1 then 1 else l.depth })
  else if l.kind == 1 && l.owner == self then some (0, { l with depth := l.depth + 1 })
  else if tries then some (16, l)
  else if l.kind == 2 && l.owner == self then some (35, l)
  else none

/-- The thread `self` unlocks the lock: the number that it gets, and the lock then. An ordinary lock does not look
at who unlocks it, nor at whether it is taken. -/
def unlock (l : LockState) (self : Int) : Int × LockState :=
  if !l.valid then (22, l)
  else if (l.kind == 1 || l.kind == 2) && l.owner != self then (1, l)
  else if l.kind == 1 && l.depth > 1 then (0, { l with depth := l.depth - 1 })
  else (0, { l with taken := 0, owner := 0, users := l.users - 1, depth := if l.kind == 1 then 0 else l.depth })

/-- Destroying the lock: the number that this gives, and the lock then. -/
def destroy (l : LockState) : Int × LockState :=
  if l.kind ≥ 0 && l.users != 0 then (16, l) else (0, { l with kind := -1 })

end LockState

/-- The type of a number of a lock. -/
def shortTy : Ty := .num (.int .int32)

/-- The numbers of four bytes from `address` on, `count` of them. -/
def readShorts (address count : Nat) : EvalM (List Int) := do
  let .list ns _ ← readRef (← placeAt (.array shortTy count) address) | noValue address "too little memory"
  pure (ns.toList.map fun n => (ScalarInt.ofInt .int32 (n.bits?.getD 0)).toInt)

/-- Writes the numbers `ns`, each of four bytes, from `address` on. -/
def writeShorts (address : Nat) (ns : List Int) : EvalM Unit := do
  writeRef (← placeAt (.array shortTy ns.length) address (vacant := true)) (.packed (ns.map fun n => .num (.int (.ofInt .int32 n))))

/-- The lock at `address`. -/
def readLock (address : Nat) : EvalM LockState := do
  let ns ← readShorts address 5
  let n (k : Nat) : Int := ns.getD k 0
  pure { taken := n 0, depth := n 1, owner := n 2, users := n 3, kind := n 4 }

/-- Writes the lock `l` at `address`. -/
def writeLock (address : Nat) (l : LockState) : EvalM Unit :=
  writeShorts address [l.taken, l.depth, l.owner, l.users, l.kind]

/-- The place of the first number of the lock at `address`, which stands for the lock where threads meet. -/
def lockPlace (address : Nat) : EvalM Ref := placeAt shortTy address

/-- The number of the thread that runs, as a lock keeps it. That of `main` is the number of the process. -/
def threadNumber : EvalM Int := do pure (processNumber + ((← get).threads.races.map (·.self)).getD 0)

/-- Changes the lock at `address` by `change`, and gives the first part of its result. No other thread finds the lock half done,
so the accesses to it are those of an atomic value. Taking a free lock learns what its last owner did, and freeing it hands that on. -/
def onLock {α : Type} (address : Nat) (change : LockState → α × LockState) : EvalM α := do
  if (← get).threads.races.isNone then
    let (r, l) := change (← readLock address)
    writeLock address l
    return r
  let place ← lockPlace address
  withRaces fun s => (none, { s with atomic := some { place with path := [] } })
  let old ← readLock address
  let (r, l) := change old
  if old.taken == 0 && l.taken != 0 then withRaces fun s => (none, s.acquire place true)
  writeLock address l
  if old.valid && l.taken == 0 then withRaces fun s => (none, s.release place true false)
  withRaces fun s => (none, { s with atomic := none })
  noteAccess (← placeAt (.array byteTy 16) address) .atomicWrite
  pure r

/-- `pthread_mutex_init(address, options)`, where `options` is 0 or leads to the kind of the lock. -/
def makeLock (address options : Nat) : EvalM Int := do
  let kind ← if options == 0 then pure 0 else do pure ((← readShorts options 1).headD 0)
  if kind < 0 || kind > 15 then throw (.outside "a lock of C with an attribute other than its kind")
  writeShorts address [0, 0, 0, 0, kind, 0, 0, 0, 0, 0]
  pure 0

/-- `pthread_mutex_lock(address)`. -/
def waitForLock (address : Nat) : EvalM Int := do
  let self ← threadNumber
  let ask (mark : Int) : EvalM (Option Int) := onLock address fun l => match l.ask self false mark with
    | some (n, l) => (some n, l)
    | none => (none, { l with taken := 2 })
  if let some n ← ask 1 then return n
  if (← get).threads.others == 0 then throw (.outside "a lock that is taken already, which waits for ever")
  await (.lock (← lockPlace address))
  -- The thread goes on only when the lock is free, and no other one runs before it takes it.
  if let some n ← ask 2 then return n
  throw (.outside "a lock that changes while a thread waits for it")

/-- Runs the function `f` of `lockFunctions` on the lock at the first of `args`. -/
def runOnLock (f : Name) (args : List Int) : EvalM ForeignResult := do
  let address := (args.headD 0).toNat
  turn
  let n : Int ← match f with
    | "pthread_mutex_init" => makeLock address (args.getD 1 0).toNat
    | "pthread_mutex_lock" => waitForLock address
    | "pthread_mutex_trylock" => do
      let self ← threadNumber
      onLock address fun l => (l.ask self true 1).getD (16, l)
    | "pthread_mutex_unlock" => do
      let self ← threadNumber
      onLock address (·.unlock self)
    | _ => onLock address (·.destroy)
  return given .int32 n

end MojoGrimoire.Interp
