import MojoGrimoire.Core.WrittenValue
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
      | .index, t | .indexBy _, t =>
        match subscriptError prog (fun x => (fd.params.find? (·.name == x)).map (·.ty)) (some t) [s] with
        | some e => throw e
        | none => return (← subscripted prog t).2
      | .mut _, t => pure t
      | .pointee, .list _ => throw (.noMatchingMethod "__getitem__")
      | _, _ => throw (.escapingReference fd.name)

/-- The error of the name `o` in the origin of the function `fd`, which has
no parameter `o` (#1596): a name of nothing, a field or a method among them,
is unknown, an overloaded function has no one value, and a type, a trait, a
constant or a compile-time parameter (both marked by `constMark`), a
`Bool`, `None`, or a function declared once has a value, but none with a place in memory.
Neither has a value written there, unless it uses a name of nothing (`spelledName`). -/
def originNameError (prog : Program) (fd : FunDecl) (o : Name) : CheckError :=
  if o.startsWith constMark || ["True", "False", "None"].contains o then .escapingReference fd.name else
  if let some (xs, _) := spelled? valueMark o then
    let unknown := xs.find? fun x => nameKind prog x == .unknown && !fd.params.any (·.name == x)
    unknown.elim (.escapingReference fd.name) .unknownVariable else
  match nameKind prog o with
  | .unknown => .unknownVariable o
  | .overloaded => .ambiguousCall o
  | _ => .escapingReference fd.name

/-- Rejects an origin of the parameter `x` of `fd`, kept under `key`, that names
no parameter before it (`originNameError`), or one that is used by value, whose
place is not the caller's (#1822). -/
def refPresent (prog : Program) (key : Name) (fd : FunDecl) (x : Name) : Except CheckError Unit := do
  let refs := refOrigins prog key
  for o in (refs.lookup x).getD [] do
    if isOpenRoot o.root then continue
    let some prm := (fd.params.takeWhile (·.name != x)).find? (·.name == o.root)
      | throw (originNameError prog fd o.root)
    if prm.conv != .ref && (refs.lookup prm.name).isNone && byValueIn prog prm.ty then
      throw (.escapingReference fd.name)

/-- Checks the origins of all parameters of `fd` (`refPresent`). -/
def refsPresent (prog : Program) (key : Name) (fd : FunDecl) : Except CheckError Unit :=
  (refOrigins prog key).forM fun (x, _) => refPresent prog key fd x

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

/-- Rejects a function whose origin is not made of its parameters
(`originNameError`), or of one not passed `read`, `mut`, `ref` or `var`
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
    let some prm := fd.params.find? (·.name == o) | throw (originNameError prog fd o)
    if prm.conv == .read && byValueIn prog prm.ty && byValue.get then partsPresent prog fd *> throw (.escapingReference fd.name)
    pure prm
  registerOrigins prog key fd byValue os
  unless prms.all fun prm => prm.conv == .read || prm.conv == .mutable || prm.conv == .ref ||
      prm.conv == .owned do
    throw (.invalidOrigin fd.name)

end MojoGrimoire.Check
