import MojoGrimoireGen.Statements.Grammar

/-!
Statements for the setup `run.template`, whose getters, setters, calls and
destructors print (#1427). Most are valid, so that the whole output shows
the order in which a statement evaluates and destroys its operands.
-/

namespace MojoGrimoireGen.Statements

/-- The grammar of the statements for `run.template`. `late` is a subscript
that a getter reads, `at` is one that is also an index of a list, and `I`,
`L` and `B` are expressions of the types `Int`, `List[Int]` and `Bool`. -/
def runs : Grammar where
  words := [
    ("late", ["r[c]", "r[V(1)]", "ri[1]", "ri[0]", "ri[x]", "r[c2]"]),
    ("at", ["ri[1]", "[ri[1]]", "[ri[0]]", "r[V(1)]", "[r[V(1)]]", "[n[1]]"]),
    ("arith", ["+", "-", "*"]),
    ("cmp", ["==", "<", "!=", ">="]),
    ("logic", ["and", "or"])]
  leaves := [
    ("I", [(2, "1"), (4, "x"), (6, "{late}"), (12, "[{late}]"), (2, "n[1]"), (2, "[x]"),
      (4, "s(1)"), (3, "ri.bump()"), (2, "mu(x)"), (1, "c.v"), (1, "[[{late}]]")]),
    ("L", [(5, "[{late}, x]"), (3, "[c.v, [{late}]]"), (2, "xs"), (2, "[{late}]")]),
    ("B", [(5, "{late} {cmp} [{late}]"), (2, "[{late}] {cmp} x")])]
  branches := [
    ("I", [(3, "ri[{I}]"), (4, "[ri[{I}]]"), (4, "add({I}, {I})"), (2, "own({I}, {I})"),
      (8, "({I} {arith} {I})"), (2, "-{I}"), (2, "lf({L}, {I})"), (2, "lv({L}, {I})"),
      (2, "k.m({I}, {I})"), (2, "rd(c, {I})"), (1, "len({L})"), (2, "xs[{at}]")]),
    ("L", [(10, "[{I}, {I}]"), (4, "[{I}]")]),
    ("B", [(10, "{I} {cmp} {I}"), (4, "({I} < {I} {logic} {I} == {I})"),
      (2, "not {I} == {I}"), (2, "xs == {L}")])]
  statements := [
    "print({I})", "print({I}, {I})", "print({B})", "print(add({I}, {I}))",
    "print({I} {arith} {I})", "print(lf({L}, {I}))", "print(arr[{at}], {I})",
    "var y: Int = {I}\nprint(y)", "var y = {I}\nprint(\"y\")",
    "var y: List[Int] = [[{late}], x]\nprint(y[0])",
    "var y = [[{late}], [{late}]]\nprint(\"y\")",
    "var k2 = K({I}, {I})\nprint(k2.v)",
    "x = {I}\nprint(x)", "x += {I}\nprint(x)", "x = {I} + c.v\nprint(x)",
    "x = [{late}]\nx = [ri[x]]", "xs = {L}\nprint(len(xs))", "k.v = {I}\nprint(k.v)",
    "ri[{I}] = {I}", "r[c] = {I}", "ri[[{late}]] = [{late}]",
    "xs[{at}] = {I}\nprint(xs[1])", "arr[{at}] = {I}\nprint(arr[1])",
    "xs.append({I})\nprint(len(xs))", "xs.insert({at}, {I})\nprint(len(xs))",
    "xs.resize({at}, {I})\nprint(len(xs))", "xs.extend({L})\nprint(len(xs))",
    "for i in range({late}):\n    print(i)", "for i in range([{late}]):\n    print(i)",
    "for i in range({at}, {I}):\n    print(i)",
    "if {B}:\n    print(\"t\")", "while {B}:\n    break", "_ = {I}", "return {I}"]

end MojoGrimoireGen.Statements
