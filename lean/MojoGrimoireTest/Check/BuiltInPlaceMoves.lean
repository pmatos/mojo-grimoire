import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
A call that builds its result inside a list element of an argument it
takes by value (#1272). The pin-recorded examples are in
`ownership/built_in_place_*`. These guards also check which place is
blamed.
-/

namespace MojoGrimoireTest.Check.BuiltInPlaceMoves
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

private def decls : List String :=
  ["@fieldwise_init", "struct Cell(Movable):", "    var n: Int", "", "",
    "struct H(Movable):", "    var cs: List[Cell]", "",
    "    def __init__(out self):", "        self.cs = [Cell(1)]", "",
    "    def done(deinit self) -> Cell:", "        return Cell(len(self.cs))", "",
    "    def eat(var self) -> Cell:", "        return Cell(len(self.cs))", "",
    "    def look(self) -> Cell:", "        return Cell(len(self.cs) + 1)", "",
    "    def __add__(var self, n: Int) -> Cell:", "        return Cell(n)", "",
    "    def __radd__(var self, n: Int) -> Cell:", "        return Cell(n)", "",
    "    def __neg__(var self) -> Cell:", "        return Cell(1)", "", "",
    "@fieldwise_init", "struct S(Movable):", "    var n: Int", "",
    "    def take(self, var cs: List[Cell]) -> Cell:", "        return Cell(len(cs))", "",
    "    def mix(var self, var cs: List[Cell]) -> Cell:", "        return Cell(len(cs))", "",
    "    def __add__(self, var o: List[Cell]) -> Cell:", "        return Cell(len(o))", "",
    "    def __sub__(self, o: List[Cell]) -> Cell:", "        return Cell(len(o) + 1)", "", "",
    "def take(var cs: List[Cell]) -> Cell:", "    return cs.pop()", "", "",
    "def wrap(var c: Cell) -> Cell:", "    return c^", "", "",
    "def look(cs: List[Cell]) -> Cell:", "    return Cell(len(cs) + 1)", "", "",
    "def mk(var cs: List[Cell], out r: Cell):", "    r = Cell(len(cs))", "", "",
    "def main():"]

private def result (body : List String) : Option Outcome :=
  (parseSubset ("\n".intercalate (decls ++ body.map ("    " ++ ·)))).toOption.map (run · 5000)

private def list (body : List String) : Option Outcome :=
  result (["var cs: List[Cell] = [Cell(1)]", "var s = S(1)"] ++ body)

private def struct (body : List String) : Option Outcome :=
  result (["var h = H()"] ++ body)

private def moved : Option Outcome → Bool
  | some (.rejected ⟨"main", .uninitializedUse _⟩) => true
  | _ => false

private def rejected (err : CheckError) : Option Outcome := some (.rejected ⟨"main", err⟩)

private def conflict (p : Place) : Option Outcome := rejected (.argumentExclusivity p)

-- The argument of a call, also through a reference to the destination,
-- as a named result, and beside the receiver of a method.
#guard list ["cs[0] = take(cs^)"] == conflict (.var "cs")
#guard list ["ref r = cs[0]", "r = take(cs^)"] == conflict (.var "cs")
#guard list ["cs[0] = mk(cs^)"] == conflict (.var "cs")
#guard list ["cs[0] = s.take(cs^)"] == conflict (.var "cs")
#guard list ["cs[0] = s^.mix(cs^)"] == conflict (.var "cs")
#guard struct ["h.cs[0] = take(h.cs^)"] == conflict (.field (.var "h") "cs")

-- The receiver that a method or an operator takes by value.
#guard struct ["h.cs[0] = h^.done()"] == conflict (.var "h")
#guard struct ["h.cs[0] = h^.eat()"] == conflict (.var "h")
#guard struct ["h.cs[0] = (h^) + 1"] == conflict (.var "h")
#guard struct ["h.cs[0] = 1 + h^"] == conflict (.var "h")
#guard struct ["h.cs[0] = -(h^)"] == conflict (.var "h")
#guard list ["cs[0] = s + cs^"] == conflict (.var "cs")

-- It wins over flow errors, and typing errors precede it.
#guard list ["var i: Int", "cs[i] = take(cs^)"] == conflict (.var "cs")
#guard list ["if False:", "    cs[0] = take(cs^)"] == conflict (.var "cs")
#guard list ["cs[0] = take(cs^)", "print(missing)"] == conflict (.var "cs")
#guard list ["cs[missing] = take(cs^)"] == rejected (.unknownVariable "missing")

-- A borrowing parameter or receiver may not borrow the list either, even
-- immutably (#1396): it borrows the transfer, `cs^` (#1594).
#guard list ["cs[0] = look(cs^)", "print(cs[0].n)"] == conflict (.transferred (.var "cs"))
#guard list ["cs[0] = s - cs^", "print(cs[0].n)"] == conflict (.transferred (.var "cs"))
#guard struct ["h.cs[0] = h^.look()", "print(h.cs[0].n)"] == conflict (.transferred (.var "h"))

-- A separate source and a call that is not the whole value move nothing
-- into the destination.
#guard list ["var ds: List[Cell] = [Cell(2)]", "cs[0] = take(ds^)", "print(cs[0].n)"] ==
  some (.finished ["2"])
#guard struct ["var g = H()", "h.cs[0] = g^.eat()", "print(h.cs[0].n)"] == some (.finished ["1"])
#guard moved (list ["cs[0] = wrap(take(cs^))"])
#guard moved (list ["cs.append(take(cs^))"])

end MojoGrimoireTest.Check.BuiltInPlaceMoves
