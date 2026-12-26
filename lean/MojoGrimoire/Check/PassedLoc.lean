import MojoGrimoire.Check.HeldTypes
import MojoGrimoire.Check.PointerUse
import MojoGrimoire.Core.Closure

/-!
The locations that a call is passed, and which of them clash (#381).

A location passed `mut` must be disjoint from every other location of the
call. Two places are compared by their shapes: distinct fields are disjoint,
and two elements of one list or array are not. A pointer passed to a call is
a location too, that of its target, whatever holds the pointer (#1822).
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- Whether two places may be the same location or overlap: one is the other
or a field of it. -/
def overlaps (p q : Place) : Bool :=
  let (x, a) := splitPlace p
  let (y, b) := splitPlace q
  x == y && (a.isPrefixOf b || b.isPrefixOf a)

/-- The shape of the place `p` (`shapeOf`), or `none` when it cannot be
typed, an error that the call reports elsewhere. -/
def placeShape (prog : Program) (p : Place) : CheckM (Option Shape) :=
  tryCatch (do pure (some (← shapeOf prog p))) fun _ => pure none

/-- A location passed to a call: the convention it is passed by, the place
reported when it is aliased, the places it may be with their shapes
(`placeShape`), the error of a view that cannot be passed, the name of its
parameter, whether a pointer in the argument leads to it (`pointerLocs`), and whether it is one of what a
closure refers to, which only a call of that closure tells (`PassedLoc.passedTo`). -/
structure PassedLoc where
  conv : Conv
  place : Place
  places : List Place
  shapes : List (Option Shape) := []
  misfit : Option CheckError := none
  param : Name := ""
  pointed : Bool := false
  captured : Bool := false

/-- The location `l` as the call of `f` passes it: one of what a closure refers to only where `f` is a method of the
struct that a closure became. -/
def PassedLoc.passedTo (f : Name) (l : PassedLoc) : PassedLoc :=
  { l with captured := (calleeMethod f).any (isClosureName ·.1) && isCapturedName l.param }

/-- The places of the location `l`, each with its shape when it is known. -/
def PassedLoc.located (l : PassedLoc) : List (Place × Option Shape) :=
  if l.shapes.length == l.places.length then l.places.zip l.shapes else l.places.map (·, none)

/-- The place `p` passed by the convention `c`. A reference counts as every
place it may point into; through the part that a reference returned by a
call points to, those are any parts of its origins (`placeShapes`). -/
def passedPlace (prog : Program) (c : Conv) (p : Place) : CheckM PassedLoc := do
  let vars := (← get).vars
  if throughPart vars p then
    let shapes ← tryCatch (placeShapes prog p) fun _ => pure []
    if !shapes.isEmpty then
      return { conv := c, place := p, places := shapes.map fun _ => p, shapes := shapes.map some }
  let places := resolvePlace vars p
  let shapes ← places.mapM (placeShape prog)
  pure { conv := c, place := p, places, shapes }

/-- The kinds and origins of the pointers in a value of the type `u`, passed for the type `t`, each
after those that `t` declares: those of a list or an array are its elements'. -/
def heldPairs : Ty → Ty → List (HeldOrigin × HeldOrigin)
  | .listIter _ (.pointer l b), .listIter _ (.pointer k a)
  | .listIter _ (.held l b), .listIter _ (.held k a) => [((l, b), (k, a))]
  | .struct s, .struct u => (heldParts s).2.zip (heldParts u).2
  | .list t, .list u | .array t _, .array u _ => heldPairs t u
  | _, _ => []

/-- The locations that the pointers in the argument `a`, passed to the
parameter `prm`, name: every place in the origin of each, which the call may
change when neither the pointer nor the parameter's type only reads it
(`pointerConv`, #1822). -/
def pointerLocs (prog : Program) (prm : Param) (a : Expr) : CheckM (List PassedLoc) := do
  if !holdsPointer prm.ty then return []
  let env := scopeOrigins prog (← get).vars
  let some t := exprTyAt prog env a | return []
  (heldPairs prm.ty t).filterMapM fun ((declared, wanted), (kind, given)) => do
    let o := if wanted.places.isEmpty || wanted.places.any (isOpenRoot ·.root) then given else wanted
    let p :: ps := o.places.map (·.place) | return none
    -- The library's own comparisons take two values with the same origins.
    if o.places.all (isHeldSlot ·.root) then return none
    let places := p :: ps
    return some { conv := pointerConv declared kind, place := p, places, shapes := ← places.mapM (placeShape prog)
                  param := prm.name, pointed := true }

/-- The places that the pointers in the value of the operand `e` may point to,
a call, which must stay valid until its operation starts (#1822). -/
def pointedLocs (prog : Program) (e : Expr) : CheckM (List Place) := do
  let t ← match e with
    | .call f _ | .withDrops (.call f _) _ _ _ => pure ((callSig prog f).toOption.map (·.result))
    | .method p m args | .withDrops (.method p m args) _ _ _ => tryCatch (do
        pure ((methodSig prog (← placeTy prog p) m args.length).toOption.map (·.result))) fun _ => pure none
    | _ => pure none
  let t ← settledResult prog e t
  let ps := (t.map originParts).getD []
  -- The places that a pointer itself points to, which the program wrote.
  let own := ((t.filter namesPlaces).bind pointerTy?).elim [] (·.2.2.places)
  ((ps.filter fun q => !isOpenRoot q.root && q.root != consumedRoot).map (·.place)).mapM fun q => do
    -- The content of a text, which a view shows, is no place that a program can read.
    if let .index p _ := q then
      if (← placeTy prog (← typedPrefix prog p)) == .string then return if own.any (·.place == q) then q else p
    -- A field of each element that a loop visits is none of the list, which is what has to be valid.
    typedPrefix prog q

/-- Whether places of the shapes `a` and `b` may overlap: one is the other
or a part of it. Every element of a list or an array is one step of the
shape, so two elements may be the same, but distinct fields of elements
are disjoint, as the compiler finds them (#381). A part that a reference
returned by a call points to may be any of its origin's parts (`stepRests`). -/
def shapesOverlap (a b : Shape) : Bool :=
  a.1 == b.1 && (!(stepRests a.2 b.2).isEmpty || !(stepRests b.2 a.2).isEmpty)

/-- Whether the place `a`, of shape `sa`, passed mutably, clashes with the
place `b`, of shape `sb`: they may overlap (`shapesOverlap`, or
`overlaps` when a shape is not known). An element passed `mut` beside its
list passed immutably clashes too, and so do two parts of what the cases of
one `union` hold. -/
def clashes (a : Place) (sa : Option Shape) (b : Place) (sb : Option Shape) : Bool :=
  match caseHolder? a, caseHolder? b, sa, sb with
  | some p, some q, _, _ => overlaps p q
  | _, _, some x, some y => shapesOverlap x y
  | _, _, _, _ => overlaps a b

/-- A location passed `mut` must be disjoint from every other location
passed to the same call (`clashes`). A location passed by any other
convention, `ref` included, is passed immutably: two immutable borrows
may overlap. Two locations of one closure that are the same places do not
clash: a variable that it captures and a pointer to that variable (#1822). -/
def checkExclusive (locs : List PassedLoc) : CheckM Unit := do
  if let some e := locs.findSome? (·.misfit) then throw e
  go locs []
where
  /-- Checks each location against those before and after it. -/
  go : List PassedLoc → List PassedLoc → CheckM Unit
    | [], _ => pure ()
    | l :: rest, seen => do
      let clash (o : PassedLoc) := !(l.captured && o.captured && l.places == o.places) && l.located.any fun (a, sa) =>
        o.located.any fun (b, sb) => clashes a sa b sb
      if l.conv == .mutable && (seen ++ rest).any clash then
        throw (CheckError.argumentExclusivity l.place)
      go rest (l :: seen)

end MojoGrimoire.Check
