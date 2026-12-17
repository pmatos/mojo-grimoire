import MojoGrimoireGen.Statements.Grammar

/-!
Statements for the setup `error.template`, whose getters copy their index or
take a function value (#1427). Most hold two or more errors, so that the
class of the first one shows the order in which a statement is checked.
-/

namespace MojoGrimoireGen.Statements

/-- The grammar of the statements for `error.template`. `i` is an operand,
often a wrong one, `fn` and `copied` are values of a function type and of the
struct `C`, and `I`, `L` and `B` are expressions written where an `Int`, a
list or a condition is expected. `E` is any of the three. -/
def errors : Grammar where
  words := [
    ("i", ["1", "1", "x", "rc[c]", "rc[c]", "ri[h]", "ri[h]", "ri[apply]", "rii[1]", "zz",
      "p.nope", "p", "True", "c.v", "nc[c]", "[ri[h]]", "[rc[c]]"]),
    ("fn", ["rf[h]", "rf[apply]", "h", "apply", "g", "rf[g]"]),
    ("copied", ["rg[h]", "rq[h]", "rq[apply]", "rg[apply]", "c"]),
    ("other", ["c", "zz", "rg[apply]", "C()", "p"]),
    ("value", ["p", "k", "xs", "arr"]),
    ("arith", ["+", "-", "*"]), ("sum", ["+", "-"]),
    ("cmp", ["==", "<", "!=", ">="]), ("logic", ["and", "or"]),
    ("op", ["+", "-", "*", "//", "%", "<", "==", "!=", ">="])]
  leaves := [
    ("I", [(6, "1"), (4, "x"), (10, "rc[c]"), (8, "ri[h]"), (4, "ri[apply]"), (2, "ri[g]"),
      (2, "nc[c]"), (2, "ni[h]"), (2, "zz"), (2, "p.nope"), (3, "p"), (2, "True"),
      (1, "rc[c^]"), (1, "c.v"), (6, "[{i}]"), (4, "rii[1]")]),
    ("L", [(6, "[{i}, {i}]"), (2, "[{i}]"), (2, "xs"), (1, "[{i}, {i}, {i}]")]),
    ("B", [(1, "True"), (1, "rc[c] == 1"), (1, "ri[h] == 1"), (1, "zz"), (1, "x < rc[c]")]),
    ("E", [(4, "{i}"), (2, "[{i}, {i}]")])]
  branches := [
    ("I", [(4, "rii[{I}]"), (2, "use1({I})"), (4, "use2({I}, {I})"), (4, "({I} {arith} {I})"),
      (2, "-{I}"), (4, "rli[{L}]"), (4, "len({L})"), (4, "usell({L}, {I})"),
      (2, "k.m({I}, {I})"), (1, "rb[{B}]"), (2, "xs[{I}]"), (2, "usea({L}, {I})"),
      (2, "wa.m({L}, {I})"), (1, "({L} + {I})"), (1, "K({I}, {I})"), (3, "[{I}]"),
      (1, "arr[{I}]"), (2, "xs[{L}]"), (1, "arr[{L}]")]),
    ("L", [(12, "[{I}, {I}]"), (2, "[{I}]"), (2, "[{I}, {I}, {I}]"), (2, "({L} {arith} {L})"),
      (1, "mk2({I}, {I})"), (2, "[{L}, {L}]"), (1, "({L} * {I})"), (2, "List[Int]({E})")]),
    ("B", [(8, "{I} {cmp} {I}"), (2, "not {B}"), (4, "({B} {logic} {B})"),
      (6, "{L} {cmp} {L}"), (1, "not {L}"), (1, "{L} {cmp} {I}"), (1, "({L} {logic} {B})")]),
    ("E", [(4, "{I}"), (3, "{L}"), (1, "{B}")])]
  statements := [
    "print({I})", "print({I}, {I})", "print({B})", "print({L})", "print(-{L})", "print(not {L})",
    "print({L} {op} {E})", "print({I} {op} {E})", "print(k {sum} {E})", "print(p {sum} {E})",
    "print({I} {sum} {value})", "print(xs[{L}])", "print(arr[{L}])", "print(List[Int]({E}))",
    "print(len({I}))", "print(len({I}, {I}))",
    "var y = {E}", "var y: Int = {E}", "var y: Bool = {E}", "var y: P = {E}", "var y: Nope = {E}",
    "var x = {E}", "var y: List[Int] = {L}", "var y: Array[Int, 2] = {L}",
    "var y: List[List[Int]] = [{L}, {L}]", "var y = List[Int]({I}, {I})",
    "var y = K({I}, {I})", "var y = K({L})", "var y = W({E})", "var y = P({E}, {I})",
    "var y = P({E})",
    "var y = [{copied}, {other}]", "var y: List[C] = [{copied}, {other}]",
    "x = {E}", "x {arith}= {E}", "xs = {L}", "xs += {L}", "xss = [{L}]",
    "xs[{I}] = {I}", "xs[{L}] = {I}", "arr[{L}] = {I}", "xss[0] = {L}", "rii[{I}] = {I}",
    "rc[c] = {I}", "ri[h] = {I}", "rli[{L}] = {I}", "rq[h] = {other}", "sl[0] = {L}",
    "sa[0] = {L}", "w0.ys = {L}", "k.v = {I}",
    "xs.append({E})", "xs.extend({E})", "xs.insert({I}, {I})", "xs.resize({I}, {I})",
    "xs.nomethod({I}, {I})", "xss.append({L})", "xss.extend([{L}])",
    "k.mm({I}, {I})", "k.nomethod({I})", "nofn({I}, {E})", "x({I}, {E})", "g({I})",
    "g({I}, {I})", "h({L})", "use2({I})", "use2({I}, {I}, {I})", "usell({I}, {L})",
    "usell2([{L}, {L}], {I})", "usem({I}, {I})", "usem(x, {I})", "usec(c, {I})",
    "usec({I}, {I})", "usec({copied}, {I})", "useb1({copied}, {I})", "takef({fn}, {E})",
    "if {E}:\n    print(1)", "while {E}:\n    break", "for i in range({E}):\n    print(i)",
    "for i in range({I}, {I}):\n    print(i)",
    "_ = {E}", "_: Int = {E}", "_: List[Int] = {L}", "return {E}"]

end MojoGrimoireGen.Statements
