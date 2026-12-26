import MojoGrimoire.Check.Fit
import MojoGrimoire.Check.HeldCalls
import MojoGrimoire.Check.PassedLoc

/-!
The parameters whose references have an origin of their own, `ref [o] x: T`
(#1822).

The origin says which places a call may pass for the parameter. An origin
parameter `[o: Origin]` is the place that the first parameter with it takes,
or what the first pointer with it points to; every later one takes that place
or a part of it, and so does what every later pointer points to. An origin
written with an earlier parameter, `ref [a] x`, is the place that is passed
for `a`, which only a parameter passed `ref` gives.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The fit of a call of the function under `key`, whose parameters are
`params`: a place that may not be changed, passed to a parameter of an origin
`[o: MutOrigin]`, has a type that does not convert, unless the parameter's
type is used by value. -/
def boundFit (prog : Program) (key : Name) (params : List Param) (fit : Fit) : Fit :=
  let changing := (refOrigins prog key).filter fun (_, os) => os.any (·.canChange? == some true)
  if fit matches .call && !changing.isEmpty &&
      params.all (fun p => !(changing.any (·.1 == p.name) && byValueIn prog p.ty)) then .bound else fit

/-- The places that the part `o` of the origin of the parameter `x` stands for
when a call passes `passed` for the parameters `params`: none when nothing
before `x` says, and no place when what says it gives none. -/
def sharedPlaces (prog : Program) (refs : List (Name × List OriginPart)) (params : List Param)
    (passed : List PassedOrigin) (x : Name) (o : OriginPart) : Option (List OriginPart) :=
  let before := params.takeWhile (·.name != x)
  let located (y : Name) : Option Located := (passed.find? (·.name == y)).map fun a => ⟨a.ty, .of a.places, a.kind⟩
  if isOpenRoot o.root then before.findSome? fun p =>
    match refs.lookup p.name with
    | some os => if os.any (·.root == o.root) then (located p.name).map (·.origin.places) else none
    | none => (passed.find? (·.name == p.name)).bind fun a =>
      ((bindOpen p.ty a.ty).lookup o.root).map (·.1.places)
  else if before.any fun p => p.name == o.root && (p.conv == .ref || (refs.lookup p.name).isSome) then
    ((o.resolve prog located).map (·.origin.places)).orElse fun _ => some []
  else some []

/-- The error of a call of the function under `key`, declared with the signature `sig`,
with the receiver `self` and the arguments `args`, that passes a place outside
the origin of its parameter, as a location to check after the arguments
(`checkExclusive`). -/
def sharedLocs (prog : Program) (key : Name) (sig : Signature) (self : Option Place) (args : List Expr) :
    CheckM (List PassedLoc) := do
  let named := match calleeMethod key with
    | some (s, _, _) => if (heldParts s).2.isEmpty then [] else namedOrigins prog s
    | none => []
  let refs := refOrigins prog (match calleeMethod key with
    | some (s, m, false) => heldStruct s ++ "." ++ m
    | _ => key)
  -- The call of a function's value has checked what the value's struct passes on (`calledSelf`).
  if refs.isEmpty || (← get).vars.any (·.name == calledSelf) then return []
  let env := scopeOrigins prog (← get).vars
  let recv := match sig.self, self.bind (placeAt prog env) with
    | some s, some l => [⟨s.name, l.ty, l.origin, passedKind s.conv (some l)⟩]
    | _, _ => []
  let passed := recv ++ passedArgs prog env sig.params args
  let outside (a : PassedOrigin) (os places : List OriginPart) : Option CheckError := do
    let given := os.filterMap fun q => (named.lookup q.root).join
    if given.any (·.2 == .any) then none
    let wanted ← os.mapM fun q => match (named.lookup q.root).join with
      | some g => some g.2.places
      | none => sharedPlaces prog refs sig.allParams passed a.name q
    if !places.isEmpty && places.all fun q => wanted.flatten.any fun w => q.within w then none
      else some (.typeMismatch a.ty a.ty)
  let misfit := passed.findSome? fun a => match refs.lookup a.name with
    | some os => outside a os a.places
    | none => ((sig.allParams.find? (·.name == a.name)).map (bindOpen ·.ty a.ty)).getD [] |>.findSome?
      fun (x, o, _) => if refs.any (·.2.any (·.root == x)) then outside a [⟨x, []⟩] o.places else none
  return (misfit.map fun e => { conv := .read, place := .var key, places := [], misfit := some e }).toList

end MojoGrimoire.Check
