import VersoManual
import MojoGrimoire.Interp.ForeignLocks
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Locks of C: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Interp.lockFunctions MojoGrimoire.Interp.runOnLock
*Rule: `pthread_mutex_*`.* A lock is 40 bytes at an address that the program chooses. Zero bytes
are a lock that is free.

- `pthread_mutex_lock` waits until the lock is free, and takes it. Other threads go on meanwhile.
- `pthread_mutex_trylock` does not wait. It gives 16 when the lock is taken, and otherwise takes it.
- `pthread_mutex_unlock` frees the lock, whichever thread holds it.
- `pthread_mutex_init` and `pthread_mutex_destroy` leave a lock that is free.

A thread that waits for a lock that it holds waits for ever. A program in which no thread can go
on has no result, so it is outside the subset.
:::

:::readable MojoGrimoire.Interp.onLock MojoGrimoire.Interp.lockState MojoGrimoire.Interp.takeLock
*Definition: what a lock hands on.* The thread that takes a lock knows all that the one that freed it
did before. So accesses of two threads that both hold the lock do not race. The operations on the lock
itself do not race with each other either.
:::

```pins
MojoGrimoire.Interp.lockFunctions 12140808711235318585

MojoGrimoire.Interp.runOnLock 1585294383105670373

MojoGrimoire.Interp.onLock 13194196708747363589

MojoGrimoire.Interp.lockState 17887008916993764798

MojoGrimoire.Interp.takeLock 17574913354355997455
```
