import MojoGrimoire.Check.Cycles
import MojoGrimoire.Core.Foreign
import MojoGrimoire.Check.ErrorTypes

/-!
The phases in which the checker goes through a program, which report the
compiler's tiers of errors, and what each of them records or orders.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The phases of the checker, which report the compiler's tiers of errors
(`MojoGrimoire.Check.checkProgram`): `type`, the errors that the
compiler reports while it parses, `flow`, those of its pass manager, and
`inst`, those of its instantiation of functions (#96 part 7). Each phase
skips the checks of the others, so that in the type phase every variable
is whole and no reference is invalidated. -/
inductive Phase where
  | type
  | flow
  | inst
  deriving BEq

/-- What the instantiation phase records in a body, in order, for the
order of its callees (`MojoGrimoire.Check.checkInst`): a call of the
body `callee`, an error that fails as a call does, a negative constant
index of a list (#96 part 7), a call of the C function `name`, which passes
and takes values of the kinds given (#1907), a write of a text to a writer that
is no descriptor, or a write to a descriptor by the body `writer` (#2509). -/
inductive InstEvent where
  | call (callee : Name)
  | fail (err : CheckError)
  | foreign (name : Name) (args result : List ForeignKind)
  | text
  | sends (writer : Name)
  deriving BEq

/-- The stages of the flow phase in a function, in the order in which the
compiler's pass manager reports their errors (#96 part 5): the uses of
values and what the function leaves at its returns, in the order of the
body, then the values that die although they must be destroyed by a call
(#2051), and then the values that may not end (#159). The checks of uses run
in every stage, and each of the others in its own; that of deaths reads the
explicit body (`MojoGrimoire.Check.abandonedValue`). -/
inductive Stage where
  | uses
  | deaths
  | ends
  deriving BEq

/-- What the call of a late getter does once the operation that it is an operand of calls it: the places
that it changes and those that its arguments move. -/
structure Waiting where
  changed : List Place
  moved : List Place
  deriving BEq

end MojoGrimoire.Check
