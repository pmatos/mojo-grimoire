import MojoGrimoire.Check.PointerTypes
import MojoGrimoire.Parse.Generics

/-!
Calls that make a value of a struct with origin parameters and leave out an origin that no argument
gives (#2509): `V(raw=n)`, where `Self.o` is in the type of no parameter of the initializer. Only
brackets give it then, `V[o](raw=n)`, and what the place of the call expects does not.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- Whether the initializer `fd` of the struct `s` of the program leaves one of the struct's own origins to brackets. -/
def leavesOwnOrigin (prog : Program) (s : Name) (fd : FunDecl) : Bool :=
  let own := (fd.params.head?.elim [] (originParts ·.ty)).map (·.root) |>.filter fun x => isOpenRoot x && x.startsWith "$Self"
  let written := fd.params.tail.flatMap (originParts ·.ty) ++ (prog.markers.filter (baseName ·.1 == s ++ ".__init__")).flatMap fun (_, m) =>
    (m.refs.filter fun (x, _) => fd.params.any (·.name == x)).flatMap (·.2)
  own.any fun x => written.all (·.root != x)

/-- The program `prog` in which each call that leaves out such an origin fits no initializer. One with brackets has
its type written before it, and keeps its name, as a constant does (`madeConstant`). The origins of a hidden instance of
a generic type (`isAppliedName`) are those of its arguments in brackets. -/
def withUngivenOrigins (prog : Program) : Program :=
  let held := prog.structs.filter fun sd => !isAppliedName sd.name && (sd.init.toList ++ sd.replacedInits).any (leavesOwnOrigin prog sd.name)
  if held.isEmpty then prog else
  let leaves (f : Name) : Bool := (heldParts f).2.isEmpty && (calleeStruct prog f).any fun sd => sd.init.any fun fd =>
    held.any fun h => (f == h.name || f.startsWith (h.name ++ ".") || f.startsWith (h.name ++ "$")) && leavesOwnOrigin prog h.name fd
  mapFuns prog <| FunDecl.mapIn id fun
    | .call f args => if !madeConstant (.call f args) && leaves f then .call (noMatchName f) args else .call f args
    | .list t [.call f args] =>
      let named := match t with
        | .struct s => !(heldParts s).2.isEmpty && isNoMatchName f && (markedBaseName f).startsWith (heldStruct s)
        | _ => false
      .list t [.call (if named then markedBaseName f else f) args]
    | e => e

end MojoGrimoire.Parse
