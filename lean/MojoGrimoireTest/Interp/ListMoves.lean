import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Tests of the moves that the methods of a list make of its elements (#1824).
Each expected output is the compiler's (the pinned nightly), as
`tests/sweep/list-moves/` records it.
-/

namespace MojoGrimoireTest.Interp.ListMoves

open MojoGrimoire.Parse MojoGrimoire.Interp

/-- A struct whose copies, moves and deaths print. -/
private def item : String :=
"struct MV(Copyable, Movable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __init__(out self, *, copy: Self):
        self.n = copy.n + 100
        print(\"copy\", copy.n)

    def __init__(out self, *, deinit move: Self):
        self.n = move.n
        print(\"move\", move.n)

    def __del__(deinit self):
        print(\"del\", self.n)


"

/-- What the lines `body` print once `l`, a list of the items 1 to `n`,
which has room for as many as `room` says, is made. -/
private def printed (n : Nat) (room : Option Nat) (body : List String) : List String :=
  let made := "var l = List[MV]()" :: (room.toList.map fun k => s!"l.reserve({k})") ++
    (List.range n).map fun i => s!"l.append(MV({i + 1}))"
  let source := item ++ "def main():\n" ++
    "\n".intercalate ((made ++ "print(\"--\")" :: body ++ ["print(\"--\")", "print(len(l))"]).map ("    " ++ ·))
  match parseSubset source with
  | .ok prog => match run prog 1000000 with
    | .finished ls => ((ls.dropWhile (· != "--")).drop 1).takeWhile (· != "--")
    | _ => ["no result"]
  | .error _ => ["not read"]

-- An element that comes in moves once, and all the others when the list grows.
#guard printed 2 (some 8) ["l.append(MV(3))"] == ["move 3"]
#guard printed 2 none ["l.append(MV(3))"] == ["move 1", "move 2", "move 3"]
#guard printed 1 (some 8) ["l.append(l[0].copy())"] == ["copy 1", "move 101"]
#guard printed 1 none ["l.reserve(3)", "l.reserve(3)"] == ["move 1"]

-- `insert` moves the elements behind the new one up, from the last.
#guard printed 3 (some 8) ["l.insert(1, MV(9))"] == ["move 3", "move 2", "move 9"]
#guard printed 2 none ["l.insert(0, MV(9))"] ==
  ["move 1", "move 2", "move 2", "move 1", "move 9"]

-- `pop` moves its element out of the list and out of the method.
#guard printed 3 (some 8) ["_ = l.pop()"] == ["move 3", "move 3", "del 3"]
#guard printed 3 (some 8) ["_ = l.pop(0)"] == ["move 1", "move 2", "move 3", "move 1", "del 1"]

-- An exchange is three moves, and none of an element with itself.
#guard printed 3 (some 8) ["l.reverse()"] == ["move 1", "move 3", "move 1"]
#guard printed 3 (some 8) ["l.swap_elements(1, 1)"] == []
#guard printed 3 (some 8) ["l.swap_elements(0, 2)"] == ["move 1", "move 3", "move 1"]

-- `unsafe_set` destroys the old element first; `clear` moves nothing.
#guard printed 2 (some 8) ["l.unsafe_set(0, MV(8))"] == ["del 1", "move 8"]
#guard printed 2 (some 8) ["l.clear()"] == ["del 1", "del 2"]

-- A span is copied once the list has room; a list moves its elements over.
#guard printed 1 none ["l.resize(3, MV(7))"] == ["move 1", "copy 7", "copy 7", "del 7"]

end MojoGrimoireTest.Interp.ListMoves
