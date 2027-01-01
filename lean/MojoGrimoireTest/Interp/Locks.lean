import MojoGrimoire.Driver.Main

/-!
Tests of locks (#2510): those of C, and the types of `std.utils.lock` and
`std.experimental.sync`. The rule is checked by the probes of `tests/sweep/locks/` and
`tests/sweep/lock-guards/`; this is one test of each part of it.
-/

namespace MojoGrimoireTest.Interp.Locks

open MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp MojoGrimoire.Driver

/-- What the program `source` prints, or the class of its error, or what stops its run. -/
private def result (source : String) : Except String (List String) :=
  match parseSubset source with
  | .error (.rejected r) => .error (CheckError.className r.error)
  | .error (.syntax e) => .error s!"syntax: {e.message}"
  | .error (.outside what) => .error what.message
  | .ok prog => match run prog 100000 with
    | .rejected r => .error (CheckError.className r.error)
    | .finished out => .ok out
    | .outside what _ => .error what
    | .failed (.dataRace _) _ => .error "a data race"
    | _ => .error "stopped"

private def prints (source : String) (out : List String) : Bool := (result source).toOption == some out

private def gives (source error : String) : Bool :=
  match result source with
  | .error e => e == error
  | .ok _ => false

private def head : String := "from std.ffi import c_int, external_call
from std.time import sleep
from std.utils.lock import BlockingScopedLock, BlockingSpinLock
from std.experimental.sync import Mutex

def at[T: AnyType](a: Int) -> Pointer[T, MutUntrackedOrigin]:
    return Pointer[T, MutUntrackedOrigin](unsafe_from_address=a)

"

/-- A program where `main` and a thread both run `work(x)`, `n` times each, on a `made`. -/
private def shared (type made work : String) : String := head ++ s!"
struct Shared:
    var lock: {type}
    var n: Int
    def __init__(out self):
        self.lock = {made}
        self.n = 0

def step(mut s: Shared):
    for _ in range(3):
{work}

def other(x: Int) abi(\"C\") -> Int:
    step(at[Shared](x)[])
    return 0

def main():
    var s = Shared()
    var t = UInt64(0)
    _ = external_call[\"pthread_create\", c_int](Pointer(to=t), Int(0), other, Int(Pointer(to=s)))
    step(s)
    _ = external_call[\"pthread_join\", c_int](t, Int(0))
    print(s.n)
"

-- Between a lock and its end no other thread comes, for each kind of lock.
#guard prints (shared "BlockingSpinLock" "BlockingSpinLock()" "        s.lock.lock(1)
        s.n += 1
        _ = s.lock.unlock(1)") ["6"]

#guard prints (shared "BlockingSpinLock" "BlockingSpinLock()" "        with BlockingScopedLock(s.lock):
            var n = s.n
            sleep(0.001)
            s.n = n + 1") ["6"]

#guard prints (shared "Mutex[Int]" "Mutex(0)" "        var g = s.lock.lock()
        var n = g[]
        sleep(0.001)
        g[] = n + 1
        s.n = g[]
        _ = g") ["6"]

#guard prints (shared "Array[Int64, 5]" "Array[Int64, 5](fill=0)" "        var p = Int(Pointer(to=s.lock))
        _ = external_call[\"pthread_mutex_lock\", c_int](p)
        s.n += 1
        _ = external_call[\"pthread_mutex_unlock\", c_int](p)") ["6"]

-- Without the lock they race.
#guard gives (shared "Mutex[Int]" "Mutex(0)" "        var g = s.lock.lock()
        g[] += 1
        s.n += 1") "a data race"

-- `pthread_mutex_trylock` does not wait.
#guard prints (head ++ "def main():
    var m = Array[Int64, 5](fill=0)
    var p = Pointer(to=m)
    print(external_call[\"pthread_mutex_trylock\", c_int](p), external_call[\"pthread_mutex_trylock\", c_int](p))
    print(external_call[\"pthread_mutex_unlock\", c_int](p), external_call[\"pthread_mutex_trylock\", c_int](p))
") ["0 16", "0 0"]

-- A lock that is taken cannot be destroyed, and one that was destroyed cannot be taken. The program can read all this.
#guard prints (head ++ "def main():
    var m = Array[Int64, 5](fill=0)
    var p = Pointer(to=m)
    print(external_call[\"pthread_mutex_lock\", c_int](p), external_call[\"pthread_mutex_destroy\", c_int](p))
    print(external_call[\"pthread_mutex_unlock\", c_int](p), m[0], m[1], m[2])
    print(external_call[\"pthread_mutex_destroy\", c_int](p), external_call[\"pthread_mutex_lock\", c_int](p), m[2])
") ["0 16", "0 0 0 0", "0 22 4294967295"]

-- The kind counts without the bit for locks of several processes, and one of a special kind is outside the subset.
#guard prints (head ++ "def main():
    var m = Array[Int64, 5](fill=0)
    var p = Pointer(to=m)
    m[2] = 129
    print(external_call[\"pthread_mutex_lock\", c_int](p), external_call[\"pthread_mutex_lock\", c_int](p), m[0] >> 32)
    m[2] = 5
    print(external_call[\"pthread_mutex_lock\", c_int](p), external_call[\"pthread_mutex_destroy\", c_int](p))
") ["0 0 2", "22 16"]

#guard gives (head ++ "def main():
    var m = Array[Int64, 5](fill=0)
    m[2] = 50
    print(external_call[\"pthread_mutex_lock\", c_int](Pointer(to=m)))
") "a lock of C of a special kind"

-- A guard ends after its last use, and one with no name after its operation.
#guard prints (head ++ "def main():
    var m = Mutex(1)
    var g = m.lock()
    g[] += 1
    print(Int(m.lock()[]) + Int(m.lock()[]))
") ["4"]

-- A guard that is still used holds the mutex, and a thread that waits for itself never goes on.
#guard gives (head ++ "def main():
    var m = Mutex(1)
    print(m.lock()[] + m.lock()[])
") "a lock that is taken already, which waits for ever"

-- The value of a guard with no name is only for reading.
#guard gives (head ++ "def main():
    var m = Mutex(1)
    m.lock()[] += 1
") "immutablePlace"

-- `g[]` counts as a change of the whole mutex.
#guard gives (head ++ "def main():
    var m = Mutex[List[Int]]([1, 2])
    var g = m.lock()
    print(g[][0], g[][1])
") "invalidatedReference"

-- Only the owner frees a spin lock.
#guard prints (head ++ "def main():
    var l = BlockingSpinLock()
    l.lock(3)
    print(l.unlock(4), l.counter.load(), l.unlock(3), l.counter.load())
") ["False 3 True -1"]

-- Only an import gives a name of the library.
#guard gives (head ++ "def main():
    var g: LockGuard[Int, MutUntrackedOrigin]
    print(1)
") "unknownVariable"

end MojoGrimoireTest.Interp.Locks
