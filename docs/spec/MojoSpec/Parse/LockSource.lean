import VersoManual
import MojoGrimoire.Parse.LockSource
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Locks of the library: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.spinWaiterSource MojoGrimoire.Parse.spinLockSource
*Rule: `BlockingSpinLock`.* A spin lock holds the number of its owner, or -1
while it is free, in its field `counter`. `l.lock(n)` waits until the lock is free and stores
`n`, which may be any `Int`. `l.unlock(n)` frees the lock and gives `True` if `n` is the number in it, and
otherwise it does nothing and gives `False`. Any thread that knows the number may unlock.

A thread that locks twice waits for itself, and nothing but `unlock` frees the lock: a
`return`, an error or the end of the thread does not.

`SpinWaiter().wait()` lets the other threads go on. What its field `storage` holds has no
meaning, and no waiter can be made at compile time. So a constant can hold a spin lock,
but no constant can lock one.
:::

:::readable MojoGrimoire.Parse.scopedLockSource
*Rule: `BlockingScopedLock`.* It refers to a spin lock for a `with`:

```
from std.utils.lock import BlockingScopedLock, BlockingSpinLock

def main():
    var l = BlockingSpinLock()
    with BlockingScopedLock(l):
        print(l.counter.load() == -1)
    print(l.counter.load())
```

This prints `False` and `-1`. Making it takes no lock. `__enter__` locks with the address of
the scoped lock as the owner, and `__exit__` unlocks with that address, so the lock is free after each way
out of the block. A scoped lock that has moved has another address, and frees nothing.
:::

:::readable MojoGrimoire.Parse.mutexSource
*Rule: `Mutex` and `LockGuard`.* A `Mutex[T]` owns a value. `m.lock()` waits until no
guard holds `m`, and gives a guard, whose `g[]` is the value:

```
from std.experimental.sync import Mutex

def main():
    var m = Mutex(1)
    var g = m.lock()
    g[] += 1
    print(m.lock()[])
```

This prints 2. The guard frees the mutex when it ends, which is after its last
use, as for every value. So `g` has ended when `m` is locked again. A guard that is still
used after the second `lock` makes the thread wait for itself.

- `m.lock()[]` is the value of a guard with no name, which only gives it for reading.
- The origin of a guard is the whole mutex, and `g[]` can change it. So a reference to an element of
  a list in the value is not valid after another `g[]` or `m.lock()`.
- `Mutex[T]()` holds `T()`, and needs a `T` that is `Defaultable`. `Mutex(v)`, and a move of the
  mutex, need one that is `Movable`.
- What a thread did before it freed the mutex is known to the thread that locks it next, so two
  threads that change the value only through guards do not race.
- No mutex can be made at compile time.
- The type of a guard can name an address space after its origin, which is `AddressSpace.GENERIC`.
:::

:::readable MojoGrimoire.Parse.lockSource MojoGrimoire.Parse.foreignLockCall? MojoGrimoire.Parse.lockSlots
*Definition: which of them a program has.* A program has the types that it imports. One
that it does not import, but that these need, has no name that a program can write.
:::

```pins
MojoGrimoire.Parse.spinWaiterSource 16448034454111485008

MojoGrimoire.Parse.spinLockSource 4414027037904178788

MojoGrimoire.Parse.scopedLockSource 9372720483476886971

MojoGrimoire.Parse.mutexSource 1623206757514332103

MojoGrimoire.Parse.lockSource 12635039642595943946

MojoGrimoire.Parse.foreignLockCall? 7268141077236676124

MojoGrimoire.Parse.lockSlots 5864557223326608349
```
