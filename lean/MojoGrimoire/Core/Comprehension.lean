import MojoGrimoire.Core.Conditional

/-!
How a program holds a comprehension, such as `[e for x in xs if c]` (#1826).

Until inference makes it a loop, a comprehension is a call of a callee that no
program can name, whose argument is its first clause. A `for` is a call of the
head of such a loop (`LoopBinding.header`) with the target, the iterable and
what follows, and an `if` one with the condition and what follows. The last
clause is followed by a call that holds the element, or the key and the
value, and whose callee tells a list from a set and a dictionary.
-/

namespace MojoGrimoire.Core

/-- The callee of a comprehension, whose argument is its first clause. -/
@[match_pattern] def compCall : Name := "$comp"

/-- The callee of the clause `if c` of a comprehension, whose arguments are
`c` and what follows. -/
@[match_pattern] def whenCall : Name := "$when"

/-- The callee of the end of a list comprehension, whose argument is the
element. -/
@[match_pattern] def elementCall : Name := "$each"

/-- The callee of the end of a set comprehension, whose argument is the
element. -/
@[match_pattern] def memberCall : Name := "$member"

/-- The callee of the end of a dictionary comprehension, whose arguments are
the key and the value. -/
@[match_pattern] def pairCall : Name := "$pair"

/-- The method that takes what the comprehension with the clauses `e` makes in
each round, by the end of the clauses. -/
def compMethod : Expr → Name
  | .call "$member" _ => "add"
  | .call "$pair" _ => "__setitem__"
  | .call "$when" [_, e] | .call _ [_, _, e] => compMethod e
  | _ => "append"

end MojoGrimoire.Core
