import MojoGrimoire.Check.OwnedOrigin

/-!
Located operands: the expressions that name a location, which an argument
passed by reference passes as it is, without copying it.

A located operand is a place, or a call of a function or a method that
returns a reference, whose origin arguments are located operands in turn:
`len(first(xs))` and `first(first(xs))` read `xs` where it is. A call of
a name that a variable in scope hides is one with no origins, so that
checking it as a call rejects it (#176). Its origins
are the places it may point into: the place itself, or the same place in
each origin of the reference it starts from, or the origins of the arguments
that a call passes to the parameters its origin names, the receiver of a
method among them. It may be changed through when its place may be, or,
for a call, when each origin argument passes on a mutable reference. A
place reached through `q^` passes on an immutable one: the compiler borrows
it as a value that cannot be changed.
A borrowed origin may be a temporary, which the compiler keeps alive as
long as the reference (#80): it is left out of the origins, and the
element of an `Int`, which the compiler passes to a `mut` or `ref`
parameter as a temporary (#222), is one; the
reference may not be changed through it. A `return` rejects it (#366),
and so does a place's index in the checker's strict pass
(`MojoGrimoire.Check.checkProgram`, #377); a subscript read late is never
left out (#378).

A `mut` or mutable `ref` argument, receiver included, must be exclusive.
A `read` parameter passed by value (`byValueIn`), such as an `Int`, a `Bool`
or a `TrivialRegisterPassable` struct, receives a copy and does not
participate in this check. Every element
of a list or an array is one location, though its distinct fields are
not, and an element of a list passed mutably to `ref` does not clash
with the list passed immutably (#381).
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- Whether the place `p` is the element of an `Int`, `k[i]`: its outermost
index is into a place of type `Int`. That is the only shape a place through
the element of an `Int` that is passed as an argument has, since an element
of an `Int` is an `Int`, which has no fields. A place whose base cannot be
typed is not one; the checks that need the type report its error. The
compiler passes such a place to a `mut` or `ref` parameter as a temporary
(#222). -/
def intElem (prog : Program) : Place → CheckM (Option Bool)
  | .index q _ => tryCatch (do pure (some ((← placeTy prog q) == .int))) fun _ => pure none
  | _ => pure (some false)

/-- Whether the place `p` is the element of an `Int`, as a boolean: its
outermost index is into a place of type `Int`. A place whose base cannot be
typed is not one. -/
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
  | .readOnly | .refParam => false
  | .alias _ m _ _ => m
  | _ => true

/-- The access `a` as a subscript sees it (#282): a `ref` parameter, whose
mutability the compiler does not know, as one that may change, and a
reference bound with `ref` as one that may change when it is subscripted
so. -/
def Access.asSubscripted : Access → Access
  | .refParam => .mutable
  | .alias os _ s t => .alias os s s t
  | a => a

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
A `ref` parameter, whose mutability the compiler does not know, does not
so; it passes on a reference that the compiler may take as mutable
(`subscriptsMutable`, #314). -/
def passedMutable (p : Place) : CheckM Bool := do
  pure ((← placeMutable p) && !throughTransfer p)

/-- Whether a variable held this way may be changed through as far as the
compiler can tell (`Access.asSubscripted`): a `ref` parameter, whose
mutability is a parameter, and a reference bound from one, may. The same
notion decides whether a subscript passes the variable to `__getitem__` as
a mutable `self` (#282), whether a `ref` argument is passed mutably (#381),
and whether a call changes a place that it passes to a `ref` parameter
(#314). -/
def Access.subscriptsMutable (a : Access) : Bool := a.asSubscripted.canChange

/-- Whether the variable of the place `p` may be changed through as far as
the compiler can tell (`Access.subscriptsMutable`); it ignores `q^`. -/
def mayChange (p : Place) : CheckM Bool := do
  pure ((← findVar (splitPlace p).1).any (·.access.subscriptsMutable))

/-- Whether the place `p` is passed on mutably, as far as the compiler can
tell: its variable may change (`mayChange`), and `p` is not reached through
`q^`, which the compiler borrows as a value that cannot be changed. A
subscript of `p` passes it to `__getitem__` as a mutable `self` so, a
`ref` parameter or a `ref self` receiver takes it as passed mutably, and a
call changes it passed to a `ref` parameter so (#314). -/
def subscriptsMutable (p : Place) : CheckM Bool := do
  if throughTransfer p then return false
  mayChange p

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

mutual
/-- The origins of the located operand `e`, and whether it may be changed
through; `none` when `e` is not one, or is a call with an origin argument
that is not one. A call of a name that a variable in scope hides is one,
with no origins, so that checking it as a call rejects it (#176). Unless
`strict` holds, such an argument, a temporary, is skipped instead: the
call then gives the origins of its other origin arguments, and may not be
changed through. A subscript read late is such a temporary too (#378). Whether a
place passes on a mutable reference is `mutableOf`: `passedMutable` for
what the reference may be changed through, `subscriptsMutable` for what
the compiler may take as passed mutably (`possibleLocation`). -/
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
    let sig ← tryCatch (do pure (methodSig prog (← placeTy prog p) m args.length).toOption)
      fun _ => pure none
    let some ⟨self, params, _, some os, _⟩ := sig | pure none
    let some (rest, mr) ← originsOf prog strict os params args mutableOf | pure none
    match self with
    | some s =>
      if os.contains s.name && !receiverByCopy p s then
        pure (some (resolvePlace (← get).vars p ++ rest, passOn s.conv (← mutableOf p) && mr))
      else pure (some (rest, mr))
    | none => pure (some (rest, mr))
  | .withDrops e _ _ _ => locOfAs prog strict e mutableOf
  | _ => pure none

/-- The place that an expression is, if it is one: a pure view of a place
argument, for the check that leaves an element of an `Int` out of origins. -/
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
  | .place p => do pure ((← throughTemp p) || (← intElemBool prog p))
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

/-- The list that a place of shape `s` is an element of, or a part of an
element of: the innermost one, the shape before its last list element. -/
def listOf (s : Shape) : Option Shape :=
  match s.2.reverse.dropWhile (· != .listElem) with
  | [] => none
  | _ :: rest => some (s.1, rest.reverse)

/-- Whether a place of shape `o` holds the whole of the place of shape `l`:
it is `l`, or a part of a struct or an array that `l` is in. -/
def holds (o l : Shape) : Bool := o.1 == l.1 && o.2.isPrefixOf l.2

/-- A location passed to a call: the convention it is passed by, the place
reported when it is aliased, the places it may be with their shapes
(`placeShape`), and whether it is passed to a `ref` parameter that the
compiler takes as passed mutably (`lent`, `subscriptsMutable`). -/
structure PassedLoc where
  conv : Conv
  place : Place
  places : List Place
  shapes : List (Option Shape) := []
  lent : Bool := false

/-- The places of the location `l`, each with its shape when it is known. -/
def PassedLoc.located (l : PassedLoc) : List (Place × Option Shape) :=
  if l.shapes.length == l.places.length then l.places.zip l.shapes else l.places.map (·, none)

/-- Whether the location `l` is passed immutably: `read`, or to a `ref`
parameter that the compiler does not take as passed mutably. -/
def PassedLoc.immutable (l : PassedLoc) : Bool := l.conv != .mutable && !l.lent

/-- The origins of the located operand `e`, as `locOf` finds them, and
whether the compiler may take it as passed mutably: each origin argument
is passed so (`subscriptsMutable`) through a parameter that passes that
on (`passOn`). A reference returned through a `read` parameter is not,
even when its argument may change. -/
def possibleLocation (prog : Program) (e : Expr) : CheckM (Option (List Place × Bool)) := do
  locOfAs prog (← get).strictOrigins e subscriptsMutable

/-- The place `p` passed by the convention `c`. A reference counts as every
place it may point into. -/
def passedPlace (prog : Program) (c : Conv) (p : Place) : CheckM PassedLoc := do
  let places := resolvePlace (← get).vars p
  let shapes ← places.mapM (placeShape prog)
  pure { conv := c, place := p, places, shapes, lent := c == .ref && (← subscriptsMutable p) }

/-- The arguments among `args` that are passed as locations: every located
operand whose parameter is `read`, `mut` or `ref`, except an `Int` or a
`Bool` passed `read`, which is copied. A call that returns a reference is
reported by its first origin. A transfer `q^` is passed as the location
`q`, mutably when the parameter is `var`, which the compiler takes it from
(#572). -/
def locationArgs (prog : Program) : List Param → List Expr → CheckM (List PassedLoc)
  | prm :: prms, a :: args => do
    let rest ← locationArgs prog prms args
    if let .transfer p := a then
      let c := if prm.conv == .owned then .mutable else prm.conv
      return (← passedPlace prog c p) :: rest
    if passedByValue prog prm then return rest
    if let .place p := a then
      if (prm.conv == .mutable || prm.conv == .ref) && (← intElemBool prog p) then return rest
      else return (← passedPlace prog prm.conv p) :: rest
    let some (o :: os, mutable) ← possibleLocation prog a | return rest
    let shapes ← (o :: os).mapM (placeShape prog)
    pure ({ conv := prm.conv, place := o, places := o :: os, shapes,
            lent := prm.conv == .ref && mutable } :: rest)
  | _, _ => pure []

/-- Whether places of the shapes `a` and `b` may overlap: one is the other
or a part of it. Every element of a list or an array is one step of the
shape, so two elements may be the same, but distinct fields of elements
are disjoint, as the compiler finds them (#381). -/
def shapesOverlap (a b : Shape) : Bool := a.1 == b.1 && (a.2.isPrefixOf b.2 || b.2.isPrefixOf a.2)

/-- Whether the place `a`, of shape `sa`, passed mutably, clashes with the
place `b`, of shape `sb`: they may overlap (`shapesOverlap`, or
`overlaps` when a shape is not known), unless `borrowed` holds, `a` being
passed to `ref` and `b` immutably, and `a` is reached through an element
of a list that `b` holds whole. The compiler accepts that call: the
callee may not change the element through `ref`, nor the list. An element
passed `mut` beside its list passed immutably is rejected, as the fixed
compiler rejects it (D-0017, #557): the compiler accepts it, but what the
callee then reads of the list depends on how it is optimized. -/
def clashes (a : Place) (sa : Option Shape) (b : Place) (sb : Option Shape) (borrowed : Bool) : Bool :=
  let overlap := match sa, sb with
    | some x, some y => shapesOverlap x y
    | _, _ => overlaps a b
  overlap && !(borrowed && match sa.bind listOf, sb with
    | some l, some o => holds o l
    | _, _ => false)

/-- A location passed `mut` or passed mutably to `ref` must be disjoint
from every other location passed to the same call (`clashes`). -/
def checkExclusive (locs : List PassedLoc) : CheckM Unit :=
  go locs []
where
  /-- Checks each location against those before and after it. -/
  go : List PassedLoc → List PassedLoc → CheckM Unit
    | [], _ => pure ()
    | l :: rest, seen => do
      let clash (o : PassedLoc) := l.located.any fun (a, sa) =>
        o.located.any fun (b, sb) => clashes a sa b sb (l.lent && o.immutable)
      if (l.conv == .mutable || l.lent) && (seen ++ rest).any clash then
        throw (CheckError.argumentExclusivity l.place)
      go rest (l :: seen)

end MojoGrimoire.Check
