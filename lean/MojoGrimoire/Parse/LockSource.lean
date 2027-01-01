import MojoGrimoire.Core.Foreign
import MojoGrimoire.Core.HelperNames
import MojoGrimoire.Parse.Monad

/-!
The locks of the library, `std.utils.lock` and `std.experimental.sync.mutex` (#2510), as
declarations in the language itself, for a program that imports a name of them
(`MojoGrimoire.Parse.withBuildSources`). The rule is in `tests/sweep/locks/README.md` and
`tests/sweep/lock-guards/README.md`.

A spin lock is an atomic number, the owner or -1, and a thread that waits for it sleeps for
a moment each time that it has looked, longer each time: two threads that take the lock in turns
would else always meet at the same places. A mutex has a lock of C in memory of its own
(`MojoGrimoire.Interp.runOnLock`), so a thread that waits for it takes no turns. No `SpinWaiter`
and no mutex can be made at compile time, so the text of each reads the clock. A name that
starts with `_foreign_` is that of a C function (`foreignLockCall?`).
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- `SpinWaiter`, which counts how often it has waited. -/
def spinWaiterSource : String := "
struct SpinWaiter(Defaultable):
    var storage: UInt64

    def __init__(out self):
        _ = perf_counter_ns()
        self.storage = 0

    def __deinit__(deinit self):
        pass

    def wait(mut self):
        self.storage += 1
        sleep(0.00001 * Float64(self.storage))
"

/-- `BlockingSpinLock`. -/
def spinLockSource : String := "
from std.atomic import Atomic

struct BlockingSpinLock(Defaultable):
    comptime unlocked: Int64 = -1
    comptime UNLOCKED: Int64 = -1
    var counter: Atomic[Int64]

    def __init__(out self):
        self.counter = Atomic[Int64](-1)

    def lock(mut self, owner: Int):
        var waiter = SpinWaiter()
        while True:
            var free = Int64(-1)
            if self.counter.compare_exchange(free, Int64(owner)):
                return
            waiter.wait()

    def unlock(mut self, owner: Int) -> Bool:
        var held = Int64(owner)
        return self.counter.compare_exchange(held, -1)
"

/-- `BlockingScopedLock`, whose address is the owner. -/
def scopedLockSource : String := "
struct BlockingScopedLock[origin: MutOrigin, //]:
    comptime LockType = BlockingSpinLock
    var lock: Pointer[BlockingSpinLock, Self.origin]

    def __init__(out self, lock: Pointer[BlockingSpinLock, Self.origin]):
        self.lock = lock

    def __init__(out self, ref[Self.origin] lock: BlockingSpinLock):
        self.lock = Pointer(to=lock)

    def __enter__(mut self):
        self.lock[].lock(Int(Pointer(to=self)))

    def __exit__(mut self):
        _ = self.lock[].unlock(Int(Pointer(to=self)))
"

/-- `Mutex` and `LockGuard`, and the lock of C that a mutex has. -/
def mutexSource : String := "
from std.memory.alloc import unsafe_alloc

struct SysMutex(Defaultable, Movable):
    var _words: Pointer[Array[Int64, 5], MutUntrackedOrigin]

    def __init__(out self):
        _ = perf_counter_ns()
        self._words = unsafe_alloc[Array[Int64, 5]](1)
        self._words.unsafe_write(Array[Int64, 5](fill=0))

    def __deinit__(deinit self):
        _ = _foreign_pthread_mutex_destroy(self._words)
        self._words.unsafe_free()

    def unsafe_try_lock(mut self) -> Bool:
        return _foreign_pthread_mutex_trylock(self._words) == 0

    def unsafe_lock(mut self):
        _ = _foreign_pthread_mutex_lock(self._words)

    def unsafe_unlock(mut self):
        _ = _foreign_pthread_mutex_unlock(self._words)

struct LockGuard[T: Deinitable, origin: MutOrigin]:
    var _lock: Pointer[Mutex[Self.T], Self.origin]

    def __init__(out self, ref[Self.origin] mtx: Mutex[Self.T]):
        mtx._mtx.unsafe_lock()
        self._lock = Pointer(to=mtx)

    def __getitem__(ref self) -> ref[self, self._lock[]._data] Self.T:
        return self._lock[]._data

    def __deinit__(deinit self):
        self._lock[]._mtx.unsafe_unlock()

struct Mutex[T: Deinitable](Defaultable where conforms_to(T, Defaultable), Movable where conforms_to(T, Movable)):
    var _mtx: SysMutex
    var _data: Self.T

    def __init__(out self) where conforms_to(Self.T, Defaultable):
        self._mtx = SysMutex()
        self._data = Self.T()

    def __init__(out self, var value: Self.T, /) where conforms_to(Self.T, Movable):
        self._mtx = SysMutex()
        self._data = value^

    def lock(mut self) -> LockGuard[Self.T, origin_of(self)]:
        return LockGuard(self)
"

/-- The texts of the locks that a program needs which imports the names `asked`. -/
def lockSource (asked : List Name) : List String :=
  let has (xs : List Name) := xs.any asked.contains
  (if has spinLockNames then [spinWaiterSource] else []) ++
    (if has ["BlockingSpinLock", "BlockingScopedLock"] then [spinLockSource] else []) ++
    (if has ["BlockingScopedLock"] then [scopedLockSource] else []) ++
    if has mutexNames then [mutexSource] else []

/-- What a call of the function `f` of these texts with the arguments `args` stands for, when
it is that of a C function. -/
def foreignLockCall? (f : Name) (args : List Expr) : Option Expr :=
  (f.dropPrefix? "_foreign_").map fun g =>
    .callValue (.fn .nil (.num (.int .int32)) .abiC) (.funRef (foreignName g.toString)) args

/-- The parameters of the locks that have an origin parameter, for a file that imports `imports`:
where such a type is written, the parser reads its origins apart. -/
def lockSlots (imports : List Name) : List (Name × List HeldSlot) :=
  [("BlockingScopedLock", [⟨"origin", some .changing, .inferred⟩]),
   ("LockGuard", [⟨"T", none, .either⟩, ⟨"origin", some .changing, .either⟩, ⟨"address_space", none, .positional⟩])].filter (imports.contains ·.1)

end MojoGrimoire.Parse
