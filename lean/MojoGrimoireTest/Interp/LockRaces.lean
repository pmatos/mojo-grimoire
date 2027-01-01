import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Tests of what a lock of C hands from one thread to the next, and of the races that are left
(#2510), in several orders of turns. The probes `ho_*` of `tests/sweep/locks/` have more of the
first kind. A program with a race has no result, so these tests are the only record of the second.
-/

namespace MojoGrimoireTest.Interp.LockRaces

open MojoGrimoire.Core MojoGrimoire.Parse MojoGrimoire.Interp

/-- A thread with the body `body` and a `main` with the body `main`, which share the words `s` at the
address `x`. The first five are a lock. -/
private def ends (body main : List String) (order : ThreadOrder) : Option Outcome :=
  let lines := ["from std.ffi import c_int, external_call", "from std.time import sleep",
    "def do[f: StaticString](x: Int) -> Int:", "    return Int(external_call[f, c_int](x))",
    "def lock(x: Int): _ = do[\"pthread_mutex_lock\"](x)", "def unlock(x: Int): _ = do[\"pthread_mutex_unlock\"](x)",
    "def attempt(x: Int) -> Int: return do[\"pthread_mutex_trylock\"](x)",
    "def w(x: Int) abi(\"C\") -> Int:", "    ref s = Pointer[Array[Int64, 6], MutUntrackedOrigin](unsafe_from_address=x)[]"] ++
    body.map ("    " ++ ·) ++ ["    return 0",
    "def main():", "    var s = Array[Int64, 6](fill=0)", "    var x = Int(Pointer(to=s))", "    var t = UInt64(0)"] ++
    main.map ("    " ++ ·) ++ ["    join(t)", "    print(s[5])",
    "def start(mut t: UInt64, x: Int): _ = external_call[\"pthread_create\", c_int](Pointer(to=t), Int(0), w, x)",
    "def join(t: UInt64): _ = external_call[\"pthread_join\", c_int](t, Int(0))"]
  match parseSubset ("\n".intercalate lines ++ "\n") with
  | .ok prog => some (runIn prog { order } 1000000).1
  | .error _ => none

private def orders : List ThreadOrder := [.inTurn, .seeded 1, .seeded 2, .seeded 7]

private def prints (body main out : List String) : Bool :=
  orders.all fun order => ends body main order == some (.finished out)

/-- Whether each order leads to a data race. -/
private def races (body main : List String) : Bool :=
  orders.all fun order => ends body main order matches some (.failed (.dataRace _) _)

private def adds : List String := ["lock(x)", "s[5] += 1", "unlock(x)"]

/-- Waits until the thread has added to the last word. -/
private def polls : List String :=
  ["start(t, x)", "while True:", "    lock(x)", "    var done = s[5] == 1", "    unlock(x)", "    if done: break",
   "    sleep(0.0003)"]

-- The next owner knows of the unlock too, so it may clear the lock, and read it after its own unlock.
#guard prints adds (polls ++ ["s = Array[Int64, 6](fill=7)"]) ["7"]
#guard prints adds (polls ++ ["print(s[0], s[1], s[2])"]) ["0 0 0", "1"]

-- A thread that waits writes only the first number, and one that tries in vain writes none, so the owner can read the others.
#guard prints adds ["lock(x)", "start(t, x)", "sleep(0.01)", "print(s[1] >> 32, s[2])", "unlock(x)"] ["1 0", "1"]
#guard prints ["while attempt(x) != 0: sleep(0.0003)", "s[5] = 3", "unlock(x)"]
  ["lock(x)", "start(t, x)", "sleep(0.01)", "print(s[0], s[1] >> 32)", "unlock(x)"] ["1 1", "3"]

-- A thread that waits does write the first number.
#guard races adds ["lock(x)", "start(t, x)", "sleep(0.01)", "print(s[0])", "unlock(x)"]

-- An attempt in vain reads the first number, and learns nothing from the owner.
#guard races ["_ = attempt(x)"] ["lock(x)", "start(t, x)", "sleep(0.01)", "s[0] = 0"]
#guard races ["if attempt(x) != 0: s[5] += 1"] ["lock(x)", "start(t, x)", "s[5] += 1"]

-- Only one that takes the lock knows of the last unlock.
#guard races adds ["start(t, x)", "sleep(0.01)", "s[0] = 0"]
#guard races adds ["start(t, x)", "sleep(0.01)", "print(s[1])"]

-- The first unlock of a lock that is taken twice hands nothing on.
#guard races ["lock(x)", "lock(x)", "s[5] = 1", "unlock(x)"]
  ["s[2] = 1", "start(t, x)", "while attempt(x) == 0:", "    unlock(x)", "    sleep(0.001)", "print(s[5])"]

/-- A `main` that starts the thread and does the same itself, both on 72 bytes from `calloc` that nothing has used. -/
private def bothOnNew : List String :=
  ["var c = external_call[\"calloc\", Int](Int(9), Int(8))", "start(t, c)", "_ = w(c)"]

-- The first use of new memory is an access to the bytes that it uses only.
#guard prints adds bothOnNew ["0"]
#guard prints ["_ = attempt(x)"] bothOnNew ["0"]
#guard races ["s[5] += 1"] bothOnNew
#guard races ["lock(x)", "unlock(x)", "s[5] += 1"] bothOnNew
#guard races ["Pointer[String, MutUntrackedOrigin](unsafe_from_address=x + 48).unsafe_write(String(\"a\"))"] bothOnNew

-- A lock of the kind 3 keeps how long a thread looked, and the thread writes that once it has the lock.
#guard ends adds ["s[2] = 3", "lock(x)", "start(t, x)", "sleep(0.01)", "print(s[2])", "unlock(x)", "join(t)",
  "print(s[2] >> 32, s[2] & 7)", "start(t, x)"] .inTurn == some (.finished ["3", "2 3", "2"])
#guard ends adds ["s[2] = 3", "lock(x)", "start(t, x)", "sleep(0.01)", "unlock(x)", "sleep(0.01)", "print(s[2])"] .inTurn
  matches some (.failed (.dataRace _) _)
#guard prints adds ["lock(x)", "start(t, x)", "sleep(0.01)", "unlock(x)", "sleep(0.01)", "print(s[2])"] ["0", "1"]

end MojoGrimoireTest.Interp.LockRaces
