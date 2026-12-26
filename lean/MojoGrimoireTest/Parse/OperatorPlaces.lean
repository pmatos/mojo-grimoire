import MojoGrimoire.Driver.Main

/-!
Tests of the place that `call_location()` tells in the method of an operator (#2079). The
rule is checked by the probes `op_*` of `tests/sweep/reflection/`; these are the operands that
the tokens of an operator have, and the programs whose place is not known here.
-/

namespace MojoGrimoireTest.Parse.OperatorPlaces

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp MojoGrimoire.Driver

/-- How many tokens each operand of the first operator `op` of the text `line` has. -/
private def operands (op line : String) : Option (Nat × Nat) := do
  let toks := (lexLines line).tokens.map (·.tok) |>.filter fun
    | .newline | .indent _ => false
    | _ => true
  let i ← toks.idxOf? (.sym op)
  let (_, level) ← leveledOperators.lookup op
  pure (operandLength level true (toks.take i).reverse, operandLength level false (toks.drop (i + 1)))

#guard operands "+" "a * b + c * d + e" == some (3, 3)
#guard operands "*" "a + b * c + d" == some (1, 1)
#guard operands "**" "- a.b ** c" == some (3, 1)
#guard operands "+" "- a + f(b, c)[d]" == some (2, 9)
#guard operands "<" "x and a | b < c and y" == some (3, 1)
#guard operands "-" "return a << b - ~c == d" == some (1, 2)

#guard symbolColumns "+" "é + '+' + \"\\\"+\" += + # +" == [4, 10, 21]

/-- What a program with a struct `S` prints, or why it stops. -/
private def result (body : String) : Except String (List String) :=
  let source := "from std.reflection import call_location
struct S(ImplicitlyCopyable):
    var v: Int
    def __init__(out self): self.v = 1
    @inline(.always)
    def __add__(self, o: Int) -> Int: return call_location().column()
    @inline(.always)
    def __lt__(self, o: Self) -> Bool: return call_location().column() > 0
def main():
    var s = S()
" ++ body
  match parseSubset source with
  | .error (.rejected r) => .error (CheckError.className r.error)
  | .error (.syntax e) => .error e.message
  | .error (.outside _) => .error "outside"
  | .ok prog => match run prog 100000 with
    | .rejected r => .error (CheckError.className r.error)
    | .finished out => .ok out
    | _ => .error "stopped"

private def noPlace (body : String) : Bool := !(result body).isOk

#guard (result "    print(s + 1, s < s)\n").toOption == some ["13 True"]
#guard noPlace "    print(s.__add__(1))\n"
#guard noPlace "    print(s < s < s)\n"
#guard noPlace "    print(s^ + 1)\n"

end MojoGrimoireTest.Parse.OperatorPlaces
