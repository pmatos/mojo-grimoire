import MojoGrimoire.Comptime.Scope
import MojoGrimoire.Parse.Generics

/-!
What a run of code at compile time may reach, told by the names in the bodies.
The value of a constant is computed once these bodies are read
(`MojoGrimoire.Comptime.drainFor`).
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- Whether the method `m` writes a value as a text, or takes a part of one. -/
def writesValue (m : Name) : Bool := ["write_to", "write_repr_to", "write_string"].contains m

/-- Whether the language calls the method `m` without its name in the
program. -/
def calledByLanguage (m : Name) : Bool :=
  m.startsWith "__" || writesValue m || m.startsWith "$"

/-- Whether a `with`, a loop, `in`, or what writes or hashes a value calls the method `m`, by the arguments that it
gives. Other methods that the language calls get the receiver alone, or are chosen as `calledByOperator` says. -/
def calledByFit (m : Name) : Bool :=
  writesValue m || ["__enter__", "__exit__", "__iter__", "__next__", "__contains__", "__hash__"].contains m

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
destructor and the methods that the language calls, those that write a value
only if `writes` holds, and a function named as a value may be called. -/
def mayCall (out : Program) (writes : Bool) : Nat → List Name → List Name → List Name
  | 0, seen, _ => seen
  | n + 1, seen, names =>
    let new := (names.filter (!seen.contains ·)).eraseDups
    if new.isEmpty then seen else
    let next := (out.funs.filter (namesFunction new ·.name)).flatMap (Stmt.blockCallNames ·.body) ++
      out.structs.flatMap fun sd =>
        let whole := new.contains sd.name
        (if whole then ((sd.init.toList ++ sd.replacedInits).flatMap (Stmt.blockCallNames ·.body)) ++
          sd.fields.flatMap (Ty.structNames ·.2) else []) ++
        (sd.methods.filter fun fd => new.contains fd.name || (whole && calledByLanguage fd.name && (writes || !writesValue fd.name))).flatMap
          (Stmt.blockCallNames ·.body)
    mayCall out writes n (new ++ seen) (new.flatMap mlirReaches ++ next)

/-- The names that the run of the code that names `names` may call, and whether it
may write a value as a text: only what the program does not declare does, but
for the types of numbers. So a constant of a struct may stand in the `write_to`
of that struct. -/
def reachable (out : Program) (names : List Name) : List Name × Bool :=
  let silent (x : Name) := (NumTy.ofName? x).isSome || !(mlirReaches x).isEmpty || x == "Int" || x == "Bool" || out.funs.any (namesFunction [x] ·.name) ||
    out.structs.any fun sd => sd.name == x || sd.methods.any (·.name == x)
  let seen := mayCall out false 1000 [] names
  if seen.all silent then (seen, false) else (mayCall out true 1000 [] names, true)

/-- Whether the run of the code that may call `names`, and may write values if
`writes` holds, may reach the body at `slot`. -/
def Slot.mayRun (out : Program) (names : List Name) (writes : Bool) : Slot → Bool
  | .func i => out.funs[i]?.any (names.contains ·.name)
  | .init s | .deinit s | .replaced s _ => out.structs[s]?.any (names.contains ·.name)
  | .method s i => out.structs[s]?.any fun sd => sd.methods[i]?.any fun fd =>
      names.contains fd.name || (names.contains sd.name && calledByLanguage fd.name && (writes || !writesValue fd.name))

end MojoGrimoire.Comptime
