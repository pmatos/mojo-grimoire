import VersoManual
import MojoGrimoire.Interp.ForeignLocks
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Locks of C: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Interp.lockFunctions MojoGrimoire.Interp.runOnLock MojoGrimoire.Interp.makeLock MojoGrimoire.Interp.waitForLock
*Rule: `pthread_mutex_*`.* A lock is 40 bytes at an address that the program chooses. Zero bytes
are a lock that is free.

- `pthread_mutex_lock` waits until the lock is free, and takes it. Other threads go on meanwhile.
- `pthread_mutex_trylock` does not wait. It gives 16 when the lock is taken, and otherwise takes it.
- `pthread_mutex_unlock` frees the lock.
- `pthread_mutex_destroy` ends the use of a lock that is free. It gives 16 and changes nothing while the lock
  is taken.
- `pthread_mutex_init` makes a new lock at the address, also where one was destroyed. Its second argument is 0
  or leads to the kind of the lock. A kind over 15 is outside the subset.

Each gives 0 when it has done its work. A thread that waits for an ordinary lock that it holds waits for ever. A program in
which no thread can go on has no result, so it is outside the subset.
:::

:::readable MojoGrimoire.Interp.LockState MojoGrimoire.Interp.LockStep MojoGrimoire.Interp.LockState.plainKind MojoGrimoire.Interp.LockState.valid MojoGrimoire.Interp.LockState.special MojoGrimoire.Interp.LockState.specialLock MojoGrimoire.Interp.LockState.ask MojoGrimoire.Interp.LockState.unlock MojoGrimoire.Interp.LockState.destroy
*Rule: the bytes of a lock.* The first five numbers of four bytes say whether and how a
lock can be taken, and a program can read them: whether it is taken (1, or 2 once a thread has waited for it), how often its owner holds it, its owner, the count of its owners, and its kind.
So a copy of a lock is another lock in the same state.

- The kinds 0 and 3 are ordinary locks. Any thread can unlock one, taken or not. A thread that waits for one of the
  kind 3 looks a few times whether it is free before it sleeps.
- The owner of a lock of the kind 1 can take it again, and frees it with as many unlocks.
- The kind 2 finds mistakes: when its owner locks it again, that gives 35.
- Only the owner can unlock a lock of the kind 1 or 2. For any other thread that gives 1.
- A lock that was destroyed has the kind -1. On it, and on every kind not listed here, locking, trying and
  unlocking give 22.
- A program can write any number as the kind. Only what is left of it after division by 128 counts for locking, trying and
  unlocking. When that is 16 to 19, 32 to 35, 48 to 51 or 64 to 67, the lock is a special one, which is outside the subset.
- Two answers need numbers that only the program can have written. Locking a lock of the kind 1 gives 11 to its
  owner when the second number is -1, and unlocking a lock of the kind 2 gives 1 when it is not taken.
- Locking a lock that is free but has an owner, which is as rare, is outside the subset too.

Unlocking an ordinary lock that is free takes one from the count of its owners, and a lock whose count is
not 0 cannot be destroyed, unless the bit of 16 is set in its kind, as it is in -1.

A thread changes only the first number while it waits. An attempt in vain changes none.
:::

:::readable MojoGrimoire.Interp.looksAfter
*Definition: how long a thread looks.* The lower half $`s` of the sixth number of a lock of the kind 3 guides how
often a thread looks: up to $`2s + 10` times, and at most 100, where a longer pause counts as several times. A thread that had to wait
looked $`k` times. Once it has the lock, it adds $`(k - s) / 8` to that half, rounded towards 0.
The length of each pause depends on the clock a little, so a program cannot rely on the new number. What is given here
is one that is possible.
:::

:::readable MojoGrimoire.Interp.onLock MojoGrimoire.Interp.lockStep MojoGrimoire.Interp.lockPlace MojoGrimoire.Interp.threadNumber MojoGrimoire.Interp.readLock MojoGrimoire.Interp.writeLock MojoGrimoire.Interp.readShorts MojoGrimoire.Interp.writeShorts MojoGrimoire.Interp.shortTy
*Definition: what a lock hands on.* The thread that takes a lock knows all that the one that freed it
did before, the unlock included. So accesses of two threads that both hold the lock do not race, and the new
owner can read, replace or free the lock itself. The operations on a lock do not race with each other. Any other access to one of its
numbers races with an operation of another thread that uses the same number, unless one comes before the other.
The first unlock of a lock that its owner took twice hands nothing on, and neither does an attempt in vain. The owner is known by a number, which for `main` is that of the process.
:::

```pins
MojoGrimoire.Interp.lockFunctions 12140808711235318585

MojoGrimoire.Interp.runOnLock 12393553548639586367

MojoGrimoire.Interp.makeLock 7172446812940369514

MojoGrimoire.Interp.waitForLock 13170964596324285400

MojoGrimoire.Interp.LockState 15862623877882104299

MojoGrimoire.Interp.LockState.valid 17666358257690913622

MojoGrimoire.Interp.LockState.ask 10645862103916905147

MojoGrimoire.Interp.LockState.unlock 12063488334706737863

MojoGrimoire.Interp.LockState.destroy 1002335404215906209

MojoGrimoire.Interp.onLock 12272299836615150832

MojoGrimoire.Interp.lockPlace 4027387341602040705

MojoGrimoire.Interp.threadNumber 9452537159426724321

MojoGrimoire.Interp.readLock 11048802818488415830

MojoGrimoire.Interp.writeLock 6258368741247231868

MojoGrimoire.Interp.readShorts 8245473529637097258

MojoGrimoire.Interp.writeShorts 12505417782173997536

MojoGrimoire.Interp.shortTy 16795757790455634401

MojoGrimoire.Interp.LockStep 6094117568954769829

MojoGrimoire.Interp.LockState.plainKind 15789661530654486247

MojoGrimoire.Interp.LockState.special 9226483563752784660

MojoGrimoire.Interp.LockState.specialLock 13865799838838766902

MojoGrimoire.Interp.lockStep 15305956552516478042
MojoGrimoire.Interp.looksAfter 1910014244485502290

```
