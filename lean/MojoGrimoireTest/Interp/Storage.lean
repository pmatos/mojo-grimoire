import MojoGrimoire.Interp.Run
import MojoGrimoire.Parse.Infer

/-!
The storage of a list's elements. Its theorems say what each operation does
(`MojoGrimoire.Interp.Storage.toList_set` and the others); these checks say
that an operation on a long list costs what it costs on a short one, and
that `Storage` keeps apart what its theorems leave to its caller.
-/

namespace MojoGrimoireTest.Interp.Storage

open MojoGrimoire.Interp MojoGrimoire.Parse

private def ints (ns : List Int) : Storage Value := .ofList (ns.map .int)

private def shown (s : Storage Value) : List String := s.toList.map Value.show

/-! A change of one sequence leaves the one it was made from as it was. -/

private def long : Storage Value := ints ((List.range 1100).map Int.ofNat)

#guard shown ((long.set 1050 (.int 7)).drop 1049) == "1049" :: "7" :: (List.range 49).map (toString <| · + 1051)
#guard long[1050]?.map Value.show == some "1050"
#guard long[1100]?.isNone
#guard (long.set 1100 (.int 7)).length == 1100

/-! An element added after some were taken off takes their place. -/

#guard shown (((ints [1, 2, 3, 4]).take 2).push (.int 9)) == ["1", "2", "9"]
#guard shown (((ints [1, 2, 3, 4]).drop 3).pushMany 2 (.int 9)) == ["4", "9", "9"]
#guard shown (((long.drop 1098).append [.int 5]).append [.int 6]) == ["1098", "1099", "5", "6"]

/-! A literal is an `Int` once it is an element, and an element with no
value is counted until it is replaced. -/

#guard shown ((ints []).push (.intLit (2 ^ 64 + 3))) == ["3"]
#guard ((ints [1, 2]).set 0 .uninit).holes == 1
#guard (((ints [1, 2]).set 0 .uninit).set 0 (.int 4)).holes == 0
#guard (((ints [1, 2]).set 0 .uninit).drop 1).holes == 0
#guard (((ints [1, 2]).set 1 .uninit).drop 1).holes == 1

/-! At the end of a list each element ends, but the first stands for all when
the end of a value of its type does nothing. -/

/-- The elements that end one by one at the end of `s`. -/
private def ended (s : Storage Value) : Array String :=
  ((endElements (fun v => emit v.show) s).run ⟨#[], #[], 0, .pure [], none, [], none, {}, {}⟩).2.output

#guard ended long == #["0"]
#guard ended (ints []) == #[]
#guard ended ((ints [1, 2, 3]).set 1 .uninit) == ended (.ofList [.int 1, .uninit, .int 3])
#guard (ended ((ints [1, 2, 3]).set 1 .uninit)).size == 3
#guard (ended (.ofList [.list (ints [1]) 1, .list (ints [2]) 1])).size == 2

/-! The cost of an operation. The allocations of a run that repeats
`step` 60 times, less those of a run that does not, which sets up and
destroys the same list. -/

private def source (step : String) (n rounds : Nat) : String :=
  "struct S(Movable):\n    var xs: List[Int]\n    var n: Int\n\n" ++
  "    def __init__(out self):\n        self.xs = List[Int]()\n        self.n = 1\n\n" ++
  "    def put(mut self, i: Int, v: Int):\n        self.xs[i] = v\n\n" ++
  "    def size(self) -> Int:\n        return self.n\n\n" ++
  s!"def main():\n    var s = S()\n    s.xs.resize({n}, 1)\n    var i = 0\n    var k = 0\n" ++
  s!"    while i < {rounds}:\n        {step}\n        i += 1\n    print(k)\n"

private def cost (step : String) (n rounds : Nat) : IO Nat := do
  let .ok p := parse (source step n rounds) | throw (IO.userError "parse")
  let start ← IO.getNumHeartbeats
  let .finished _ := run p 1000000 | throw (IO.userError "run")
  pure ((← IO.getNumHeartbeats) - start)

private def steps : List String :=
  ["k += s.xs[i * 7]", "s.xs[i * 7] = i", "s.put(i * 7, i)", "k += s.size()",
    "s.xs.append(i)", "k += s.xs.pop()", "k += len(s.xs)"]

/-- The cost of the repeated steps on a list 40 times as long is at most
twice as great. -/
private def check : IO Unit := do
  for step in steps do
    let short := (← cost step 500 60) - (← cost step 500 0)
    let long := (← cost step 20000 60) - (← cost step 20000 0)
    if long > 2 * short then throw (IO.userError s!"{step}: {short} on a short list, {long} on a long one")

#guard_msgs in
#eval check
/-! One value for many elements. The others, in the same blocks too, stay. -/

private def filled : Storage Value := long.setMany 30 1000 (.int 7)

#guard shown filled == (List.range 1100).map fun i => if 30 ≤ i ∧ i < 1030 then "7" else toString i
#guard shown ((long.drop 5).setMany 1 2 (.int 0)) == "5" :: "0" :: "0" :: (List.range 1092).map (toString <| · + 8)
#guard shown (long.setMany 1000 101 (.int 7)) == shown long
#guard (((ints [1, 2, 3]).set 0 .uninit).setMany 0 2 .uninit).holes == 2
#guard (((ints [1, 2, 3]).set 0 .uninit).setMany 0 2 (.int 4)).holes == 0


end MojoGrimoireTest.Interp.Storage
