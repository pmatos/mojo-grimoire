import MojoGrimoire.Comptime.Grant
import MojoGrimoire.Comptime.OpenTypes

/-!
Which structs with parameters in brackets the parameters of another one need, before that one
can be known.
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- The structs with parameters in brackets that the type or the bounds of the
parameter `p` name. A function type names those that it uses, and not its own parameters. -/
def structsOf (source : Program) (p : CtParam) : List Name :=
  let isOpen (s : Name) : Bool := (signature? source s).any (!·.params.isEmpty)
  (p.bounds ++ Ty.structNames p.ty).flatMap fun s =>
    let words := (s.splitToList fun c => !(c.isAlphanum || c == '_')).filter isOpen
    if words.isEmpty || !(isFunctionTrait s || isOpenFunction s) then words else
      (usedNames s (((openFunction? s).map fun (sig, _) => sig.params.map (·.name)).getD [])).filter isOpen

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
