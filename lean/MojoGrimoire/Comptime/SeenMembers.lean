import MojoGrimoire.Comptime.Lookups

/-!
The members that a use sees of a struct with extensions, in a program of several files (#2503).

Where a use of a member sees only some of the extensions that give it, the program names the member
by what the use sees (`MojoGrimoire.Parse.MemberView`), and the struct has what is seen under that name. A value
of any other type has no such member, and neither does a trait: its member is found by its own
name, whatever extensions the body sees.
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- The name of the member that the name `m` of a use says beside what the use sees, if it does. -/
def memberOfView? (mark : String) (m : Name) : Option Name :=
  if mark.isEmpty then none else
  match m.splitOn (mark ++ "v") with
  | base :: rest@(_ :: _) => some (base ++ String.join (rest.map fun x => (x.dropWhile Char.isDigit).toString))
  | _ => none

/-- The name by which the member `m` of `p` is found: its own, unless the type of `p` is a struct that
an extension gives a member of that name. -/
def seenName (r : Reader) (sc : Scope) (p : Place) (m : Name) : M Name := do
  let some base := memberOfView? (← get).source.mark m | return m
  let some (.struct x) ← receiverTy r sc p | return base
  let st ← get
  let call := s!"{st.current} {Print.placeText p}.{m}"
  if !st.checking && (st.viaTrait.lookup call).isSome then return base
  let written := ((st.structs.lookup (heldStruct x)).map (·.1)).getD (heldStruct x)
  if (findStruct st.out x).any fun sd => sd.archetype || sd.trait then
    modify fun st => { st with viaTrait := (call, base) :: st.viaTrait }
    return base
  let own := ((bracketed? (.var base)).map (·.1)).getD base
  let extended := (st.source.structs.find? (·.name == written)).any fun sd =>
    (sd.methods.zip (st.source.methodOrigins sd)).any (fun (fd, origin) => fd.name == own && origin.isSome) ||
      sd.methods.any (fun fd => (memberOfView? st.source.mark fd.name) == some own)
  let constant := st.source.constants.any fun c => c.owner == some written && (memberOfView? st.source.mark c.name) == some own
  return if extended || constant || !(st.source.extensionsOf written).isEmpty && !(st.source.structs.find? (·.name == written)).any (·.fields.any (·.1 == own)) then m else base

/-- The place `p` with the member at its end named as `seenName` finds it. -/
def seenPlace (r : Reader) (sc : Scope) (p : Place) : M Place := do
  let mark := (← get).source.mark
  if mark.isEmpty then return p
  match p with
  | .field q m => if (memberOfView? mark m).isSome then return .field q (← seenName r sc q m) else return p
  | _ => return p

/-- Notes that the method `m` of `p`, a value whose type is a parameter, is one that a trait asks for: where two extensions
give a struct such a method, the call runs that of the extension with the trait (`throughTrait`). -/
def noteWitness (r : Reader) (sc : Scope) (p : Place) (m : Name) : M Unit := do
  let st ← get
  if !st.checking || !(st.givers.any (!·.traits.isEmpty)) then return
  let some (.struct x) ← receiverTy r sc p | return
  if (findStruct st.out x).any fun sd => sd.archetype || sd.trait then
    modify fun st => { st with viaTrait := (witnessCall st.current p m, m) :: st.viaTrait }

/-- The expression `e` with the member that it reads or calls named as `seenName` finds it. -/
def seenMembers (r : Reader) (sc : Scope) (e : Expr) : M Expr := do
  if (← get).source.mark.isEmpty then return e
  if let .method p m _ := e then noteWitness r sc p m
  let mark := (← get).source.mark
  let views (m : Name) := (memberOfView? mark m).isSome
  match e with
  | .place p => return .place (← seenPlace r sc p)
  | .method p m args => if views m then return .method p (← seenName r sc p m) args else return e
  | .callValue t (.place (.field q m)) args =>
    if views m then return .callValue t (.place (.field q (← seenName r sc q m))) args else return e
  | .callValue t (.place (.index (.field q m) i)) args =>
    if views m then return .callValue t (.place (.index (.field q (← seenName r sc q m)) i)) args else return e
  | _ => return e

end MojoGrimoire.Comptime
