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
it. `users` counts the owners. After these comes what the kind 3 keeps (`looksAfter`), and the rest of the 40 bytes is
not used. -/
structure LockState where
  taken : Int
  /-- How often its owner has taken a lock of the kind 1. -/
  depth : Int
  owner : Int
  users : Int
  /-- 0 for an ordinary lock, 1 for one that its owner can take again, 2 for one that finds the errors of its owner,
  3 for one whose waiters look a few times first, and -1 for one that was destroyed. -/
  kind : Int

/-- What a function does to a lock: the number that it gives, or none when the thread has to wait, the lock then, and
which numbers of the lock it reads and writes, by their order. Each function reads the kind too. -/
structure LockStep where
  gives : Option Int
  lock : LockState
  reads : List Nat := []
  writes : List Nat := []

namespace LockState

/-- The kind without what the C library of Linux does not look at when it takes or frees the lock. -/
def plainKind (l : LockState) : Int := l.kind % 128

/-- Whether the lock has a kind that can be taken. -/
def valid (l : LockState) : Bool := l.plainKind ≤ 3

/-- Whether the kind is that of a lock that outlives its owner, or that changes how urgent it is. All other kinds
over 3 are of no lock. -/
def special (l : LockState) : Bool := 16 ≤ l.plainKind && l.plainKind < 68 && l.plainKind % 16 ≤ 3

/-- What a run says that ends at such a lock. -/
def specialLock : String := "a lock of C of a special kind"

/-- The thread `self` asks for the lock, or the error says why the model has no answer. With `tries` it does not wait.
`mark` is what `taken` becomes, 2 when the thread has waited. While it waits it writes nothing but `taken`, so the owner
finds the rest as it left it. With the kind 3 it also reads how long to look, and writes that when it has the lock. -/
def ask (l : LockState) (self : Int) (tries : Bool) (mark : Int) : Except String LockStep := do
  let owns := l.owner == self
  let looks := if l.plainKind == 1 || l.plainKind == 2 && !tries then [2] else if l.plainKind == 3 && !tries then [5] else []
  if l.special then throw specialLock
  if !l.valid then return ⟨some 22, l, [], []⟩
  if l.plainKind == 1 && owns then
    return if l.depth == -1 then ⟨some 11, l, [1, 2], []⟩ else ⟨some 0, { l with depth := l.depth + 1 }, [2], [1]⟩
  if l.plainKind == 2 && owns && !tries then return ⟨some 35, l, [2], []⟩
  if l.taken != 0 then
    return if tries then ⟨some 16, l, 0 :: looks, []⟩
      else ⟨none, { l with taken := 2 }, 0 :: looks, if l.taken == 2 then [] else [0]⟩
  if l.owner != 0 && !tries then throw "a lock of C that is free and has an owner"
  let taken := { l with taken := mark, owner := self, users := l.users + 1 }
  return if l.plainKind == 1 then ⟨some 0, { taken with depth := 1 }, [], [0, 1, 2, 3]⟩
    else ⟨some 0, taken, [], if l.plainKind == 3 && mark == 2 then [0, 2, 3, 5] else [0, 2, 3]⟩

/-- The thread `self` unlocks the lock. An ordinary lock does not look at who unlocks it, nor at whether it is taken. -/
def unlock (l : LockState) (self : Int) : Except String LockStep := do
  let free := { l with taken := 0, owner := 0, users := l.users - 1 }
  if l.special then throw specialLock
  if !l.valid then return ⟨some 22, l, [], []⟩
  if l.plainKind == 1 then
    return if l.owner != self then ⟨some 1, l, [2], []⟩
      else if l.depth != 1 then ⟨some 0, { l with depth := l.depth - 1 }, [2], [1]⟩
      else ⟨some 0, { free with depth := 0 }, [], [0, 1, 2, 3]⟩
  if l.plainKind == 2 && (l.owner != self || l.taken == 0) then return ⟨some 1, l, [0, 2], []⟩
  return ⟨some 0, free, [], [0, 2, 3]⟩

/-- Destroying the lock. This does not look at whether a lock that outlives its owner is taken, nor one that was destroyed. -/
def destroy (l : LockState) : LockStep :=
  if l.kind / 16 % 2 == 0 && l.users != 0 then ⟨some 16, l, [3], []⟩ else ⟨some 0, { l with kind := -1 }, [3], [4]⟩

end LockState

/-- What the number 5 of a lock of the kind 3 is after a thread has waited for it, when it was `n`. Its low half
guides how often the next one looks whether the lock is free before it sleeps, and comes closer to how often this one
did. The compiled program adds a little to each pause, by the clock. This is what one of these additions gives. -/
def looksAfter (n : Int) : Int :=
  let low := n.bmod 65536
  let most := min (2 * low + 10) 100
  let looks := [2, 4, 8, 16, 16, 16, 16, 16, 16].foldl (fun k pause => if k < most then k + pause + 1 else k) (1 : Int)
  n - n % 65536 + (low + (looks - low).tdiv 8) % 65536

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

/-- What the step `step` does to the lock `l`, for a run. -/
def lockStep (step : LockState → Except String LockStep) (l : LockState) : EvalM LockStep :=
  match step l with
  | .ok s => pure s
  | .error e => throw (.outside e)

/-- Does the step `step` to the lock at `address`, and gives its number. No other thread finds the lock half done, so
the accesses to it are those of an atomic value, each to one number of the lock. Taking a free lock learns what its
last owner did. Freeing it hands that on, and the step itself with it, so the next owner may do anything to the lock. -/
def onLock (address : Nat) (step : LockState → Except String LockStep) : EvalM (Option Int) := do
  if (← get).threads.races.isNone then
    let s ← lockStep step (← readLock address)
    writeLock address s.lock
    return s.gives
  let place ← lockPlace address
  let note (k : AccessKind) (n : Nat) : EvalM Unit := do noteAccess (← placeAt shortTy (address + 4 * n)) k
  withRaces fun s => (none, { s with atomic := some { place with path := [] } })
  let old ← readLock address
  let s ← lockStep step old
  writeLock address s.lock
  if s.writes.contains 5 then writeShorts (address + 20) ((← readShorts (address + 20) 1).map looksAfter)
  withRaces fun s => (none, { s with atomic := none })
  (4 :: s.reads).forM (note .atomicRead)
  if old.taken == 0 && s.lock.taken != 0 then withRaces fun s => (none, s.acquire place true)
  s.writes.forM (note .atomicWrite)
  if s.writes.contains 0 && s.lock.taken == 0 then withRaces fun s => (none, s.release place true true)
  pure s.gives

/-- `pthread_mutex_init(address, options)`, where `options` is 0 or leads to the kind of the lock. -/
def makeLock (address options : Nat) : EvalM Int := do
  let kind ← if options == 0 then pure 0 else do pure ((← readShorts options 1).headD 0)
  if kind < 0 || kind > 15 then throw (.outside "a lock of C with an attribute other than its kind")
  writeShorts address [0, 0, 0, 0, kind, 0, 0, 0, 0, 0]
  pure 0

/-- `pthread_mutex_lock(address)`. -/
def waitForLock (address : Nat) : EvalM (Option Int) := do
  let self ← threadNumber
  if let some n ← onLock address (·.ask self false 1) then return n
  if (← get).threads.others == 0 then throw (.outside "a lock that is taken already, which waits for ever")
  await (.lock (← lockPlace address))
  -- The thread goes on only when the lock is free, and no other one runs before it takes it.
  onLock address (·.ask self false 2)

/-- Runs the function `f` of `lockFunctions` on the lock at the first of `args`. -/
def runOnLock (f : Name) (args : List Int) : EvalM ForeignResult := do
  let address := (args.headD 0).toNat
  turn
  let self ← threadNumber
  let n ← match f with
    | "pthread_mutex_init" => some <$> makeLock address (args.getD 1 0).toNat
    | "pthread_mutex_lock" => waitForLock address
    | "pthread_mutex_trylock" => onLock address (·.ask self true 1)
    | "pthread_mutex_unlock" => onLock address (·.unlock self)
    | _ => onLock address (pure ·.destroy)
  let some n := n | throw (.outside "a lock that changes while a thread waits for it")
  return given .int32 n

end MojoGrimoire.Interp
