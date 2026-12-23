import MojoGrimoire.Core.Conditional

/-!
How a program holds a comprehension `[e for x in xs if c]` (#1826).

Until inference makes it a loop, a comprehension is a call of a callee that no
program can name, whose argument is its first clause. A `for` is a call of the
head of such a loop (`LoopBinding.header`) with the target, the iterable and
what follows, and an `if` one with the condition and what follows. The last
clause is followed by a call that holds the element.
-/

namespace MojoGrimoire.Core

/-- The callee of a list comprehension, whose argument is its first
clause. -/
@[match_pattern] def listCompCall : Name := "$listcomp"

/-- The callee of the clause `if c` of a comprehension, whose arguments are
`c` and what follows. -/
@[match_pattern] def whenCall : Name := "$when"

/-- The callee of the end of a comprehension, whose argument is the
element. -/
@[match_pattern] def elementCall : Name := "$each"

end MojoGrimoire.Core
