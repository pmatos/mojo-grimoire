import MojoGrimoire.Check.FnTypes
import MojoGrimoire.Core.Pack
import MojoGrimoire.Parse.PackBody

/-!
Overloaded functions as values, when one of them takes any number of arguments (#1917) or returns
a reference (#934).

The type expected of the name says which of the functions it is, `var g: def(*String) thin -> Int = f`.
Such a function is a value of a struct that calls it, and a call by its name would choose
again. So the program has a copy of the function under a name of its own, for the struct to call.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The name of the copy of the `i`th function named `f`. -/
def overloadCopy (f : Name) (i : Nat) : Name := s!"{overloadMark}{i} of {f}"

/-- The program `prog` with a copy of each function that takes any number of arguments, returns a
reference or has a `ref` parameter, that is one of several of its name, and whose name some body uses without a call.
A function that was given in brackets is called by the name of its copy. -/
def withOverloadedValues (prog : Program) : Program :=
  let wanted (fd : FunDecl) := fd.origin.isSome || fd.params.any fun p => p.conv == .ref || (packOf? p.name).isSome || (keywordsOf? p.name).isSome
  let names := ((prog.funs.filter wanted).map (·.name)).eraseDups.filter fun f =>
    prog.funs.countP (·.name == f) > 1 && (prog.generics.lookup f).isNone
  if names.isEmpty || prog.funs.any (·.name.startsWith overloadMark) then prog else
  let bodies := prog.funs.map (·.body) ++ prog.structs.flatMap fun sd =>
    sd.deinit.toList ++ (sd.replacedInits ++ sd.init.toList ++ sd.methods).map (·.body)
  let called := bodies.any fun b => (Stmt.blockCallShapes b).any (·.1.startsWith overloadMark)
  let copies := (names.filter fun f => called || bodies.any (namedIn f)).flatMap fun f =>
    ((prog.funs.filter (·.name == f)).zipIdx.filter fun (fd, _) => wanted fd).map fun (fd, i) =>
      (overloadName f i, { fd with name := overloadCopy f i })
  if copies.isEmpty then prog else
  let prog' := Program.adding prog [] (copies.map (·.2))
  { prog' with
    markers := prog'.markers ++ copies.filterMap fun (f, fd) => (prog.markers.lookup f).map ((fd.name, ·))
    defaults := prog'.defaults ++ copies.filterMap fun (f, fd) => (prog.defaults.lookup f).map ((fd.name, ·)) }

end MojoGrimoire.Parse
