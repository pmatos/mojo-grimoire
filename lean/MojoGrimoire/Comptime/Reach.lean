import MojoGrimoire.Comptime.Scope
import MojoGrimoire.Parse.Generics

/-!
What a run of code at compile time may reach, told by the names in the bodies.
The value of a constant is computed once these bodies are read
(`MojoGrimoire.Comptime.drainFor`).
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- Whether the language calls the method `m` without its name in the
program. -/
def calledByLanguage (m : Name) : Bool :=
  m.startsWith "__" || m == "write_to" || m == "write_repr_to" || m.startsWith "$"

/-- Whether an operator with two operands, a subscript, an attribute or the call
of a value calls the method `m`: the pass chooses among several of its
declarations (`operatorStep`, `partCall`, `calledValue?`). -/
def calledByOperator (m : Name) : Bool :=
  inferredOperatorArity m == some 2 ||
    ["__pow__", "__ipow__", "__getitem__", "__setitem__", "__getattr__", "__setattr__", "__call__"].contains m

/-- Whether the function `f` of the file is among `names`, called or as a
value. -/
def namesFunction (names : List Name) (f : Name) : Bool := names.contains f || names.contains (namedValue f)

/-- The names that the run of the code that names `names` may call, by the
bodies of the program `out`: a struct stands for its initializers, its
destructor and the methods that the language calls, and a function named as a
value may be called. -/
def mayCall (out : Program) : Nat → List Name → List Name → List Name
  | 0, seen, _ => seen
  | n + 1, seen, names =>
    let new := (names.filter (!seen.contains ·)).eraseDups
    if new.isEmpty then seen else
    let next := (out.funs.filter (namesFunction new ·.name)).flatMap (Stmt.blockCallNames ·.body) ++
      out.structs.flatMap fun sd =>
        let whole := new.contains sd.name
        (if whole then ((sd.init.toList ++ sd.replacedInits).flatMap (Stmt.blockCallNames ·.body)) ++
          sd.fields.flatMap (Ty.structNames ·.2) else []) ++
        (sd.methods.filter fun fd => new.contains fd.name || (whole && calledByLanguage fd.name)).flatMap
          (Stmt.blockCallNames ·.body)
    mayCall out n (new ++ seen) next

/-- Whether the run of the code that may call `names` may reach the body at
`slot`. -/
def Slot.mayRun (out : Program) (names : List Name) : Slot → Bool
  | .func i => out.funs[i]?.any (names.contains ·.name)
  | .init s | .deinit s | .replaced s _ => out.structs[s]?.any (names.contains ·.name)
  | .method s i => out.structs[s]?.any fun sd => sd.methods[i]?.any fun fd =>
      names.contains fd.name || (names.contains sd.name && calledByLanguage fd.name)

end MojoGrimoire.Comptime
