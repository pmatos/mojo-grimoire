import MojoGrimoire.Check.OwnedOrigin

/-!
Located operands: the expressions that name a location, which an argument
passed by reference passes as it is, without copying it.

A place names its own location or the corresponding place in each
origin of its reference. A call returning a reference names the origins
of its origin arguments, including a method receiver. A borrowed temporary
origin lives as long as the reference but contributes no place, and the
reference cannot change through it (#80). A consumed temporary instead
leaves an uninitialized origin when the call returns (#1043). See `locOfAs` for the
mutability test and `originsOf` for transfers and temporary arguments.

For exclusivity, a location passed `mut` must be disjoint from the other
locations of the call (`clashes`); every other borrow, `ref` included, is
immutable. A `read` parameter passed by value (`byValueIn`) receives a
copy and contributes no location.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- A subscript on this type supplies a computed integer to a
reference parameter, without an origin in the base. -/
def computedElement (t : Ty) : Bool :=
  t.isNum || (rangeType? t).isSome

/-- Whether the outermost index computes an integer temporary. An
`Int` supplies its single lane (#222), a range its element (#239).
Neither place supplies the memory origin of the receiver. A place
whose base cannot be typed is left to the checks that need its type. -/
def intElem (prog : Program) : Place → CheckM (Option Bool)
  | .index q _ => tryCatch (do pure (some (computedElement (← placeTy prog q)))) fun _ => pure none
  | _ => pure (some false)

/-- Whether the outermost index computes an integer temporary. A
place whose base cannot be typed is not one. -/
def intElemBool (prog : Program) (p : Place) : CheckM Bool := do
  pure ((← intElem prog p) == some true)

/-- A variable is no element of an `Int`. -/
theorem intElemBool_var (prog : Program) (x : Name) : intElemBool prog (.var x) = pure false := rfl

/-- A field is no element of an `Int`: an `Int` has no fields. -/
theorem intElemBool_field (prog : Program) (q : Place) (f : Name) :
    intElemBool prog (.field q f) = pure false := rfl

/-- Whether a variable held this way may be changed: assigned to, or passed
`mut`. -/
def Access.canChange : Access → Bool
  | .readOnly | .refParam | .iteration => false
  | .alias _ _ m _ => m
  | _ => true

/-- A consuming loop owns each element. Its binding is fixed, but
the value may be taken or destroyed at the end of its lifetime. -/
def Access.canEnd (a : Access) : Bool := a.canChange || a == .iteration

/-- Whether the variable of the place `p` may be changed through, given the
variables in scope; a place whose variable is not in scope may not. -/
def canChangeIn (vars : List VarState) (p : Place) : Bool :=
  (vars.find? (·.name == (splitPlace p).1)).any (·.access.canChange)

/-- Whether the variable of the place `p` may be changed through; a place
whose variable is not in scope may not. It ignores `q^`: a `ref` binding to
`q^.f` may change `q.f`, as the compiler allows. A place passed on as an
argument uses `passedMutable`, and a change of the place `requireMutable`. -/
def placeMutable (p : Place) : CheckM Bool := do
  pure (canChangeIn (← get).vars p)

/-- Whether a place passes on a reference that may be changed through, as
far as the compiler knows: it may be changed through, and is not reached
through `q^`, which the compiler borrows as a value that cannot be changed.
A `ref` parameter does not. -/
def passedMutable (p : Place) : CheckM Bool := do
  pure ((← placeMutable p) && !throughTransfer p)

/-- Whether a reference that a callee returns through a parameter of
convention `c` may be changed, when its argument `m` may be: a `mut` or
`var` parameter gives a mutable reference, a `ref` parameter one as mutable
as its argument, and a `read` parameter an immutable one. -/
def passOn (c : Conv) (m : Bool) : Bool :=
  match c with
  | .mutable | .owned => true
  | .ref => m
  | _ => false

mutual
/-- Whether `e` is a subscript that Mojo reads late (`lateGetter`), or a
call that returns a reference with one among its origin arguments, at any
depth. Elaboration now names such a subscript as a temporary too (#378);
this predicate remains for the characterization lemmas of the checker. -/
def lateCall (prog : Program) : Expr → CheckM Bool
  | .call f args => do
    if lateGetter prog f then return true
    if (← findVar f).isSome then return false
    match callSig prog f with
    | .ok ⟨_, params, _, some os, _⟩ => lateArgs prog os params args
    | _ => pure false
  | .method p m args => do
    let sig ← tryCatch (do pure (methodSig prog (← placeTy prog p) m args.length).toOption)
      fun _ => pure none
    let some ⟨_, params, _, some os, _⟩ := sig | pure false
    lateArgs prog os params args
  | .withDrops e _ _ _ => lateCall prog e
  | _ => pure false

/-- Whether an argument among `args` passed to a parameter among `params`
that the names `os` of a callee's origin name is read late (`lateCall`). -/
def lateArgs (prog : Program) (os : List Name) : List Param → List Expr → CheckM Bool
  | prm :: prms, a :: args => do
    if os.contains prm.name && (← lateCall prog a) then return true
    lateArgs prog os prms args
  | _, _ => pure false
end

/-- The signature of the method `m` that a call with `n` arguments calls on
the place `p`, if `p` has it, and the place that a reference to its receiver
points into (`referent`). -/
def calledOn (prog : Program) (p : Place) (m : Name) (n : Nat) : CheckM (Option (Signature × Place)) :=
  tryCatch (do
      let t ← placeTy prog p
      pure ((methodSig prog t m n).toOption.map (·, referent t p)))
    fun _ => pure none

mutual
/-- The origins of the located operand `e`, and whether it may be changed
through; `none` when `e` is not one, or is a call with an origin argument
that is not one. A call of a name that a variable in scope hides is one,
with no origins, so that checking it as a call rejects it (#176). Unless
`strict` holds, such an argument, a temporary, is skipped instead: the
call then gives the origins of its other origin arguments, and may not be
changed through. A subscript read late is such a temporary too (#378). Whether a
place passes on a mutable reference is `mutableOf`, such as
`passedMutable`. -/
def locOfAs (prog : Program) (strict : Bool) (e : Expr) (mutableOf : Place → CheckM Bool) :
    CheckM (Option (List Place × Bool)) :=
  match e with
  | .place p => do pure (some (resolvePlace (← get).vars p, ← mutableOf p))
  | .call f args => do
    if (← findVar f).isSome then pure (some ([], false)) else
    match callSig prog f with
    | .ok ⟨_, params, _, some os, _⟩ => originsOf prog strict os params args mutableOf
    | _ => pure none
  | .method p m args => do
    let some (⟨self, params, result, some os, _⟩, target) ← calledOn prog p m args.length | pure none
    let some (rest, mr) ← originsOf prog strict os params args mutableOf | pure none
    match self with
    | some s =>
      if os.contains s.name && !receiverByCopy p s then
        let resolve := if result matches .listIter .. then iteratorOrigins else resolvePlace
        pure (some (resolve (← get).vars target ++ rest, passOn s.conv (← mutableOf p) && mr))
      else pure (some (rest, mr))
    | none => pure (some (rest, mr))
  | .withDrops e _ _ _ => locOfAs prog strict e mutableOf
  | _ => pure none

/-- The place that an expression is, if it is one: a pure view of a place
argument, for the check that leaves a computed element out of origins. -/
def placeOf : Expr → Option Place
  | .place p => some p
  | _ => none

/-- The origins of the arguments `args` passed to the parameters among
`params` that the names `os` of a callee's origin name, and whether the
reference the callee returns may be changed through. A `var` parameter
gives the place `p` of its argument `p^`, which a temporary has none of
(#888). -/
def originsOf (prog : Program) (strict : Bool) (os : List Name) (params : List Param) (args : List Expr)
    (mutableOf : Place → CheckM Bool) : CheckM (Option (List Place × Bool)) :=
  match params, args with
  | prm :: prms, a :: args => do
    let some (rest, m) ← originsOf prog strict os prms args mutableOf | pure none
    if os.contains prm.name && prm.conv == .owned then
      let vars := (← get).vars
      pure (some (match a with | .transfer p => resolvePlace vars p ++ rest | _ => rest, m))
    else if os.contains prm.name then
      if let some p := placeOf a then
        if ← intElemBool prog p then
          pure (some (rest, false))
        else
          let some (qs, mq) ← locOfAs prog strict a mutableOf
            | do pure (if strict then none else some (rest, false))
          pure (some (qs ++ rest, m && passOn prm.conv mq))
      else
        let some (qs, mq) ← locOfAs prog strict a mutableOf
          | do pure (if strict then none else some (rest, false))
        pure (some (qs ++ rest, m && passOn prm.conv mq))
    else pure (some (rest, m))
  | _, _ => pure (some ([], true))
end

/-- The origins of the located operand `e`, and whether it may be changed
through, a temporary origin argument left out (`locOfAs`): the compiler
keeps the temporary alive while the reference is used, and it may not be
changed through it (#80). In a place's index, the checker's strict pass
rejects it (`inIndex`, #377). -/
def locOf (prog : Program) (e : Expr) : CheckM (Option (List Place × Bool)) := do
  locOfAs prog (← get).strictOrigins e passedMutable

/-- The name of the function or method that `e` calls; empty for an
expression that is no call. -/
def calleeOf : Expr → Name
  | .call f _ | .method _ f _ => f
  | .withDrops e _ _ _ => calleeOf e
  | _ => ""

/-- Whether the place `p` is reached through a reference that may point
into a temporary. -/
def throughTemp (p : Place) : CheckM Bool := do
  pure (((← get).vars.find? (·.name == (splitPlace p).1)).any (·.access matches .alias _ _ _ true))

mutual
/-- Whether the located operand `e` may point into a temporary, which its
origins leave out (#80): a reference bound to one, or a call with an origin
argument that is a temporary, when `direct` holds, or that may point into
one. -/
def tempOrigin (prog : Program) (direct : Bool) : Expr → CheckM Bool
  | .place p => do
    if ← throughTemp p then return true
    unless ← intElemBool prog p do return false
    -- A range getter and its lanes supply fresh arguments. Their
    -- lifetimes matter for a binding or return, as with __getitem__.
    if direct then return true
    return !(← rangeIndexed prog p)
  | .call f args => do
    if (← findVar f).isSome then return false
    match callSig prog f with
    | .ok ⟨_, params, _, some os, _⟩ => tempArgs prog direct os params args
    | _ => pure direct
  | .method p m args => do
    let sig ← tryCatch (do pure (methodSig prog (← placeTy prog p) m args.length).toOption)
      fun _ => pure none
    let some ⟨self, params, _, some os, _⟩ := sig | pure direct
    if self.any (fun s => os.contains s.name && !receiverByCopy p s) && (← throughTemp p) then return true
    tempArgs prog direct os params args
  | .withDrops e _ _ _ => tempOrigin prog direct e
  | _ => pure direct

/-- Whether an argument among `args` passed to a parameter among `params`
that the names `os` of a callee's origin name may point into a temporary
(`tempOrigin`), but for a `var` one, which the call consumes (#888). -/
def tempArgs (prog : Program) (direct : Bool) (os : List Name) :
    List Param → List Expr → CheckM Bool
  | prm :: prms, a :: args => do
    if os.contains prm.name && prm.conv != .owned && (← tempOrigin prog direct a) then return true
    tempArgs prog direct os prms args
  | _, _ => pure false
end

/-- The shapes of a place that what it points to is taken from: those of
`placeShapes`, or, for a place that cannot be typed, its whole variable,
so that no shape is lost. -/
def placeShapesOr (prog : Program) (p : Place) : CheckM (List Shape) :=
  tryCatch (placeShapes prog p) fun _ => pure [((splitPlace p).1, [])]

mutual
/-- The places that the located operand `e` points into, as written: a
place itself, and for a call that returns a reference, those of its origin
arguments, not rewritten onto the origins of the references they go
through (`resolvePlace`). The compiler takes a reference as its origin
itself, so a place below it has the same path in the origin, by name,
whatever part of the origin the callee returns (#1395, #1404); such a
place keeps the reference's own types for its steps (`placeShapes`). A
computed element, a temporary and a transfer `p^`, which moves its
place, lie in no place of the caller. -/
def originPlaces (prog : Program) : Expr → CheckM (List Place)
  | .place p => do
    if ← intElemBool prog p then pure [] else pure [p]
  | .call f args => do
    if (← findVar f).isSome then return []
    match callSig prog f with
    | .ok ⟨_, params, _, some os, _⟩ => argPlaces prog os params args
    | _ => pure []
  | .method p m args => do
    let some (⟨self, params, _, some os, _⟩, target) ← calledOn prog p m args.length | pure []
    let rest ← argPlaces prog os params args
    match self with
    | some s => if os.contains s.name && !receiverByCopy p s then pure (target :: rest) else pure rest
    | none => pure rest
  | .withDrops e _ _ _ => originPlaces prog e
  | _ => pure []

/-- The places that the arguments `args` passed to the parameters among
`params` that the names `os` of a callee's origin name point into
(`originPlaces`). A `var` parameter takes the place of its argument `p^`
only. Another parameter borrows the place `p` of `p^`: the compiler
ignores the transfer there. -/
def argPlaces (prog : Program) (os : List Name) :
    List Param → List Expr → CheckM (List Place)
  | prm :: prms, a :: args => do
    let rest ← argPlaces prog os prms args
    if !os.contains prm.name then return rest
    let ps ← if prm.conv == .owned then
        match a with
        | .transfer p => pure [p]
        | _ => pure []
      else match a with
        | .transfer p => do if ← intElemBool prog p then pure [] else pure [p]
        | _ => originPlaces prog a
    pure (ps ++ rest)
  | _, _ => pure []
end

/-- The shapes of what the located operand `e` points to: those of the
places it points into (`originPlaces`, `placeShapesOr`), the place `p`
for `p^`, which a reference borrows. -/
def refShapes (prog : Program) (e : Expr) : CheckM (List Shape) := do
  let mut shapes := []
  let ps ← match e with
    | .transfer p => originPlaces prog (.place p)
    | _ => originPlaces prog e
  for p in ps do shapes := shapes ++ (← placeShapesOr prog p)
  pure shapes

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
(`placeShape`), and the error of a view that cannot be passed. -/
structure PassedLoc where
  conv : Conv
  place : Place
  places : List Place
  shapes : List (Option Shape) := []
  misfit : Option CheckError := none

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

/-- The arguments among `args` that are passed as locations: every located
operand whose parameter is `read`, `mut` or `ref`, except an `Int` or a
`Bool` passed `read`, which is copied. A call that returns a reference is
reported by its first origin. A transfer `q^` is passed as the location
`q`, mutably when the parameter is `var`, which the compiler takes it from
(#572). An element of an `Int` passed `mut` or `ref`, marked or not, is a
temporary (#222, #1582). A view counts by what it can change (`viewConv`). -/
def locationArgs (prog : Program) : List Param → List Expr → CheckM (List PassedLoc)
  | prm :: prms, a :: args => do
    let rest ← locationArgs prog prms args
    if let .transfer p := a then
      let c := if prm.conv == .owned then .mutable else prm.conv
      return (← passedPlace prog c p) :: rest
    if passedByValue prog prm && !isView prm.ty then return rest
    if let .place p := a then
      if (prm.conv == .mutable || prm.conv == .ref) && (← intElemBool prog p) then return rest
      let changes ← if isView prm.ty then do pure ((← locOf prog a).any (·.2)) else pure false
      return { ← passedPlace prog (viewConv prm changes) p with misfit := viewMisfit prm changes } :: rest
    if let .withDrops (.place p) _ _ _ := a then
      if ← intElemBool prog p then return rest
    let some (o :: os, changes) ← locOf prog a | return rest
    let shapes ← (o :: os).mapM (placeShape prog)
    pure ({ conv := viewConv prm changes, place := o, places := o :: os, shapes, misfit := viewMisfit prm changes } :: rest)
  | _, _ => pure []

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
list passed immutably clashes too. -/
def clashes (a : Place) (sa : Option Shape) (b : Place) (sb : Option Shape) : Bool :=
  match sa, sb with
  | some x, some y => shapesOverlap x y
  | _, _ => overlaps a b

/-- A location passed `mut` must be disjoint from every other location
passed to the same call (`clashes`). A location passed by any other
convention, `ref` included, is passed immutably: two immutable borrows
may overlap. -/
def checkExclusive (locs : List PassedLoc) : CheckM Unit := do
  if let some e := locs.findSome? (·.misfit) then throw e
  go locs []
where
  /-- Checks each location against those before and after it. -/
  go : List PassedLoc → List PassedLoc → CheckM Unit
    | [], _ => pure ()
    | l :: rest, seen => do
      let clash (o : PassedLoc) := l.located.any fun (a, sa) =>
        o.located.any fun (b, sb) => clashes a sa b sb
      if l.conv == .mutable && (seen ++ rest).any clash then
        throw (CheckError.argumentExclusivity l.place)
      go rest (l :: seen)

end MojoGrimoire.Check
