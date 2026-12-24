import MojoGrimoire.Core.Program

/-!
What a program is asked as a whole: whether some of its declarations share a
name, or whether some struct declares a member that changes how all are used.
-/

namespace MojoGrimoire.Core

/-- Whether several functions of the program have the name `f`. -/
def repeats (prog : Program) (f : Name) : Bool :=
  decide (1 < (prog.funs.filter (·.name == f)).length)

/-- Whether a struct of the program declares a copy initializer, with `copy`,
or a move initializer. -/
def declaresInit (prog : Program) (copy : Bool) : Bool :=
  prog.structs.any fun sd => if copy then sd.copyInit.isSome else sd.moveInit.isSome

/-- Whether the program has a struct whose subscripts are read late. -/
def readsLate (prog : Program) : Bool := prog.structs.any (·.readsLate)

end MojoGrimoire.Core
