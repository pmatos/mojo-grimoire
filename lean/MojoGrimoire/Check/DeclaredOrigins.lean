import MojoGrimoire.Check.PointerValid
import MojoGrimoire.Check.Traits
import MojoGrimoire.Check.StructResolution
import MojoGrimoire.Check.ErrorTypes

/-!
The origins that a function declares: each names a parameter, or a part of one, whose place
is the caller's.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- Rejects an origin of the function `fd` that names a part which its
parameter does not have: a field that is missing, an element of what has none
in memory, or what a list, which is no pointer, points to (#1822). -/
def partsPresent (prog : Program) (fd : FunDecl) : Except CheckError Unit := do
  for o in fd.origin.getD [] do
    let some prm := fd.params.find? (·.name == o.root) | pure ()
    let _ ← o.steps.foldlM (init := prm.ty) fun t s => match s, t with
      | .field f, t => fieldOf prog t f
      | .element, .list t => pure t
      | .indexBy parts, _ => throw ((indexError prog (fun x => (fd.params.find? (·.name == x)).map (·.ty)) parts).getD
          (.noMatchingMethod "__getitem__"))
      | .mut _, t => pure t
      | .pointee, .list _ => throw (.noMatchingMethod "__getitem__")
      | _, _ => throw (.escapingReference fd.name)

/-- Rejects an origin of a parameter of the function `fd`, which the program
keeps under `key`, that names no parameter before it (`unknownVariable`), or
one that is used by value, whose place is not the caller's (#1822). -/
def refsPresent (prog : Program) (key : Name) (fd : FunDecl) : Except CheckError Unit := do
  let refs := refOrigins prog key
  for (x, os) in refs do
    for o in os do
      if isOpenRoot o.root then continue
      let some prm := (fd.params.takeWhile (·.name != x)).find? (·.name == o.root)
        | throw (.unknownVariable o.root)
      if prm.conv != .ref && (refs.lookup prm.name).isNone && byValueIn prog prm.ty then
        throw (.escapingReference fd.name)

/-- Rejects register-passable origins after all their names resolve ("cannot
return 'a's origin", #225, #888), and the parts that are missing
(`partsPresent`). A parameter `ref [o] a` of the function, which the program
keeps under `key`, has one, whatever its type (#1822). -/
def registerOrigins (prog : Program) (key : Name) (fd : FunDecl) (byValue : Thunk Bool) (os : List Name) :
    Except CheckError Unit := do
  partsPresent prog fd
  let refs := refOrigins prog key
  if os.any (fun o => (refs.lookup o).isNone && fd.params.any fun p => p.name == o && registerOrigin prog p)
    && byValue.get then throw (.escapingReference fd.name)

/-- The error of the name `o` in an origin of the function `fn`, of which it is
no parameter. A function, a type or another name of the program or of the
prelude has no origin (`escapingReference`); nothing declares any other name
(#440). -/
def strayOrigin (prog : Program) (fn o : Name) : CheckError :=
  if (findStruct prog o).isSome || (findFun prog o).isSome || isModuleName o || builtinName prog o
  then .escapingReference fn else .unknownVariable o

/-- Rejects a function whose origin is not made of its parameters
(`strayOrigin`), or of one not passed `read`, `mut`, `ref` or `var`
(`registerOrigins`, #888). A reference of type
`None` is declared as any other, and its body rejected (#835).
When `byValue` holds, a `read` parameter of a type used by value
(`byValueIn`), such as `Int`, `Bool` or a `TrivialRegisterPassable` struct,
has no memory origin (`escapingReference`), which the compiler finds as it
resolves the origin's names in order, once it has resolved the types of the
parameters and the result, and before the conventions (#225). -/
def checkOrigin (prog : Program) (fd : FunDecl) (byValue : Thunk Bool) (key : Name := fd.name) : Except CheckError Unit := do
  let named := (originParts fd.result).map (·.root) |>.filter (!isOpenRoot ·)
  let tracked := fd.origin.map fun _ => fd.originNames.filter (!untrackedResults.contains ·)
  let some os := if named.isEmpty then tracked else some (tracked.getD [] ++ named) | pure ()
  let prms ← os.mapM fun o => do
    let some prm := fd.params.find? (·.name == o) | throw (strayOrigin prog fd.name o)
    if prm.conv == .read && byValueIn prog prm.ty && byValue.get then throw (.escapingReference fd.name)
    pure prm
  registerOrigins prog key fd byValue os
  unless prms.all fun prm => prm.conv == .read || prm.conv == .mutable || prm.conv == .ref ||
      prm.conv == .owned do
    throw (.invalidOrigin fd.name)

end MojoGrimoire.Check
