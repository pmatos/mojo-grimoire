import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run

/-!
Tests of moves that are not made, of where the result of a call that may raise is
built, and of the move into a temporary beside a reference (#1593, #1594). Each expected
outcome is the compiler's (the pinned nightly), as `tests/sweep/silent-moves` records it
under the name in the comment.
-/

namespace MojoGrimoireTest.Elab.SilentMoves

open MojoGrimoire.Core MojoGrimoire.Parse MojoGrimoire.Interp

/-- The declarations before `main`: `W` prints its copies, its moves and its death. -/
private def pre : List String :=
  ["struct W(ImplicitlyCopyable):", "    var n: Int",
   "    def __init__(out self, n: Int): self.n = n",
   "    def __init__(out self, *, copy: Self):", "        self.n = copy.n + 100", "        print(\"copy\", copy.n)",
   "    def __init__(out self, *, deinit move: Self):", "        self.n = move.n", "        print(\"move\", self.n)",
   "    def __deinit__(deinit self): print(\"del\", self.n)",
   "def rdw(a: W): print(\"rdw\", a.n)",
   "def ownr(var a: W, b: W): print(\"ownr\", a.n, b.n)",
   "def bw(n: Int) raises -> W: return W(n)",
   "def bo(n: Int) raises: print(\"bo\", n)",
   "def main() raises:"]

/-- Parses and runs the program of `pre` whose `main` is `body`; a syntax
error gives `none`. -/
private def runMain (body : List String) : Option Outcome :=
  match parse ("\n".intercalate (pre ++ body.map ("    " ++ ·))) with
  | .ok prog => some (run prog 100000)
  | .error _ => none

-- `y` is another name for the value of `x` while it is used whole (`e_two`).
#guard runMain ["var x = W(1)", "var y = x", "rdw(y)", "rdw(y)"] ==
  some (.finished ["rdw 1", "rdw 1", "del 1"])
-- A read of a part needs the move (`c_print`).
#guard runMain ["var x = W(1)", "var y = x", "print(y.n)"] == some (.finished ["move 1", "1", "del 1"])
-- So do a branch and a call that may raise before the use (`f_ifb`, `b_minraise`), not after it.
#guard runMain ["var x = W(1)", "var c = x.n", "var y = x", "if c > 0:", "    print(\"a\")", "rdw(y)"] ==
  some (.finished ["move 1", "a", "rdw 1", "del 1"])
#guard runMain ["var x = W(1)", "var y = x", "bo(1)", "rdw(y)"] ==
  some (.finished ["move 1", "bo 1", "rdw 1", "del 1"])
#guard runMain ["var x = W(1)", "var y = x", "rdw(y)", "bo(1)"] ==
  some (.finished ["rdw 1", "del 1", "bo 1"])
-- `x^` always moves (`c_xfer2`), and so does a value that replaces another.
#guard runMain ["var x = W(1)", "var y = x^", "rdw(y)"] == some (.finished ["move 1", "rdw 1", "del 1"])

-- The result of a call that may raise is built in a variable that something names in line
-- (`o_part`, `t_lineif`), and else moves in (`p_iftrue`, `o_unread`).
#guard runMain ["var x = bw(1)", "print(x.n)"] == some (.finished ["1", "del 1"])
#guard runMain ["var x = bw(1)", "print(x.n)", "if True:", "    print(x.n)"] == some (.finished ["1", "1", "del 1"])
#guard runMain ["var x = bw(1)", "if True:", "    print(x.n)"] == some (.finished ["move 1", "1", "del 1"])
#guard runMain ["var x = bw(1)", "print(\"a\")"] == some (.finished ["move 1", "del 1", "a"])

-- Beside a reference, a value moves into a temporary first (`r_ownrd`).
#guard runMain ["var w = W(8)", "ref r = w", "var y = W(1)", "ownr(y, r)"] ==
  some (.finished ["move 1", "ownr 1 8", "del 1", "del 8"])
#guard runMain ["var w = W(8)", "var y = W(1)", "ownr(y, w)"] ==
  some (.finished ["ownr 1 8", "del 1", "del 8"])

end MojoGrimoireTest.Elab.SilentMoves
