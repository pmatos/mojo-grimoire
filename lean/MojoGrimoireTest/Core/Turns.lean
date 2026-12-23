import MojoGrimoire.Core.Turns

/-!
Tests of the turns of the arguments of a call (#1740): the names that hold
them, and the lists put in the order of the text or of the parameters.
-/

namespace MojoGrimoireTest.Core.Turns

open MojoGrimoire.Core

#guard turnedCallee [] "f" == "f"
#guard calleeTurns (turnedCallee [2, 0, 1] "S.m") == ([2, 0, 1], "S.m")
#guard calleeTurns "f" == ([], "f")
#guard calleeName (turnedCallee [1, 0] "f") == "f"

-- `f(c=…, a=…, b=…)`: the first argument is that of the third parameter.
#guard inText [2, 0, 1] ["a", "b", "c"] == ["c", "a", "b"]
#guard inTurn [2, 0, 1] ["c", "a", "b"] == ["a", "b", "c"]

-- With no turns, and past those that the turns give, all stay in place.
#guard inText [] [1, 2] == [1, 2]
#guard inTurn [] [1, 2] == [1, 2]
#guard inText [1, 0] [1, 2, 3] == [2, 1, 3]
#guard inTurn [1, 0] [2, 1, 3] == [1, 2, 3]

-- A receiver before the arguments keeps the first turn.
#guard turnsAfter 1 [1, 0] == [0, 2, 1]
#guard turnsAfter 1 [] == []

end MojoGrimoireTest.Core.Turns
