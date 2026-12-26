import MojoGrimoire.Comptime.Grant

/-!
Which structs with parameters in brackets the parameters of another one need, before that one
can be known.
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- The structs with parameters in brackets that the type or the bounds of the
parameter `p` name. -/
def structsOf (source : Program) (p : CtParam) : List Name :=
  let words (s : Name) := s.splitToList fun c => !(c.isAlphanum || c == '_')
  ((p.bounds ++ Ty.structNames p.ty).flatMap words).filter fun s => (signature? source s).any (!·.params.isEmpty)

/-- The structs that the parameters of the structs `todo` need, and those need in
turn, with `seen`, at most `fuel` of them. -/
def neededStructs (source : Program) : Nat → List Name → List Name → List Name
  | _, seen, [] => seen
  | 0, seen, _ => seen
  | fuel + 1, seen, s :: todo =>
    let next := (((signature? source s).getD {}).params.flatMap (structsOf source)).filter (!seen.contains ·)
    neededStructs source fuel (next ++ seen) (next ++ todo)

/-- A struct that the type of the parameter `p` names and whose own parameters
need that struct, so that nothing can say what it is. -/
def selfNeeding? (source : Program) (p : CtParam) : Option Name :=
  (structsOf source p).find? fun s => (neededStructs source (source.structs.length + 1) [] [s]).contains s

end MojoGrimoire.Comptime
