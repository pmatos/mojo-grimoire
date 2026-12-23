import MojoGrimoire.Check.Expr
import MojoGrimoire.Core.Conditional

/-!
The checking of references: what a `ref` binding or a returned reference may
point into, and whether it may be changed.

A reference is bound with `ref x = e`, where `e` is a located operand
(`MojoGrimoire.Check.locOf`): a place, or a call of a function or method
that returns a reference, whose borrowed temporary origins are left out
(#80). Its origins are the places it may point into: the
place itself, or the origins of the arguments, a method's receiver
included, passed to the parameters that the callee's origin names. A
reference may be changed only when every origin may be, and a use of it
needs the place it uses initialized in every origin, so a value cannot be
moved away and then used through a reference to it.

A function returns a reference within its own origin: each origin of the
returned reference is a parameter the origin names, or a part of one
through fields and elements of arrays, at any depth. An element of a
list has an origin of its own. A `read` parameter of type `Int` or `Bool` has
no memory origin, so an origin may not name one, which the checker reports
where a body first uses the function, and at the function's own place
when no other declaration's resolution may fail first (#225, #231).
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- Check only the outer call as a location. Its ordinary argument checks
still read references. The projection changes the final result check of a
resolved call. With the identity projection this is exactly the ordinary
reference check (`checkRefCall_id`). -/
def checkRefCall (prog : Program) (project : Signature → Signature) (e : Expr) : CheckM Ty :=
  checkExprAs prog true e (project := project)

/-- Only the result projection distinguishes checking a call as a location
from checking it as a borrowed operand. -/
theorem checkRefCall_id (prog : Program) (e : Expr) :
    checkRefCall prog id e = checkExprAs prog true e := rfl

/-- Locating the result checks every operand and receiver as usual. The
binding takes the original origins from `locOf`, without reading them. -/
def locateResult (prog : Program) (e : Expr) : CheckM Ty :=
  checkRefCall prog locating e

/-- The type and origins of the reference that the call `e` returns, and
whether it may be changed: `e` is checked by reference, with its releases,
and located (`locOf`). -/
def refLocated (prog : Program) (e : Expr) : CheckM (Ty × List Place × Bool) := do
  let t ← locateResult prog e
  let some (origins, m) ← locOf prog e | throw (CheckError.notAPlace (calleeOf e))
  pure (t, origins, m)

/-- Whether the expression `e` is a call that returns a reference. -/
def returnsPart : Expr → Bool
  | .call .. | .method .. => true
  | .withDrops e _ _ _ => returnsPart e
  | _ => false

/-- What a view of a value of type `t` shows in it (#1225): a list's
elements, an array itself, which holds its elements in place, and what
another view shows, which it adds nothing to. A method of a struct or a
function gives a view of the elements of a part that only it knows, `x`. -/
def viewSteps (x : Name) : Ty → List ShapeStep
  | .list _ => [.listElem]
  | .struct _ => [.part x, .listElem]
  | _ => []

/-- The step from the list or the array that a loop goes through with the
iterator `p` to an element of it. A view is bound to the elements already. -/
def elementSteps (prog : Program) (x : Name) (p : Place) : CheckM (List ShapeStep) := do
  let v ← lookup (splitPlace p).1
  match v.access with
  | .alias (q :: _) .. => if isView v.ty then pure [] else pure (viewSteps x (← placeTy prog q))
  | _ => pure []

mutual
/-- The steps from what the operands of `e` name to the elements that a
view shows (`viewSteps`): the one that `e` gives, when `view` holds, or else
one that `e` takes, which the reference it gives goes through, or the
element that a loop visits (`elementSteps`). The bounds of a slice are no
part of them. -/
def shownSteps (prog : Program) (view : Bool) (x : Name) : Expr → CheckM (List ShapeStep)
  | .method p m _ =>
    if view then tryCatch (do pure (viewSteps x (← placeTy prog p))) fun _ => pure []
    else if m == "$element" then tryCatch (elementSteps prog x p) fun _ => pure [] else pure []
  | .call f args => match callSig prog f with
    | .ok ⟨_, params, _, some os, _⟩ => argSteps prog view x os params args
    | _ => pure []
  | .withDrops e _ _ _ => shownSteps prog view x e
  | _ => pure []

/-- The steps of `shownSteps` that an argument passed to one of the
parameters `os` gives. -/
def argSteps (prog : Program) (view : Bool) (x : Name) (os : List Name) :
    List Param → List Expr → CheckM (List ShapeStep)
  | prm :: prms, a :: args => do
    let rest ← argSteps prog view x os prms args
    if !os.contains prm.name then return rest
    let own ← if isView prm.ty then shownSteps prog true x a
      else pure (if view then viewSteps x prm.ty else [])
    pure (if own.isEmpty then rest else own)
  | _, _ => pure []
end

/-- The shapes of the elements that the view `e`, held as `x`, shows, given
those of the places it is taken from, `shapes` (#1225, `shownSteps`). -/
def viewShapes (prog : Program) (e : Expr) (shapes : List Shape) (x : Name := "$view") :
    CheckM (List Shape) := do
  let steps ← shownSteps prog true x e
  pure (shapes.map fun (y, s) => (y, s ++ steps))

/-- Install the origins and lifetime of an explicit binding or a call
that supplies a place, without evaluating any operands. A reference that
a call returns points to a part of its origins that only the callee knows
(`ShapeStep.part`): a path below it is no path in them (#1404, #1589). -/
def bindReference (prog : Program) (x : Name) (e : Expr) (t : Ty) (origins : List Place)
    (m : Bool) : CheckM Unit := do
  let shapes ← refShapes prog e
  let shapes ← if isView t then viewShapes prog e shapes x
    else if returnsPart e then do
      let steps ← shownSteps prog false x e
      pure (shapes.map fun (y, s) => (y, s ++ steps ++ [.part x]))
    else pure shapes
  let tmp ← tempOrigin prog true e
  let dead ← consumedTemp prog e
  modify fun s => { s with vars := bindOrigins x t origins shapes m tmp dead s.vars }

/-- The type of a place that a `ref` binding or a reference returned with
`ref` locates: it types the place and still rejects one reached through an
invalidated reference, but reads no value, since a binding or a return is
no use of the place. An indexed place's container is read by `refTarget`
first (`readOuterIndexBase`), so only a bare or field target may be moved away
or never initialized. Only a use of the reference then requires every
origin initialized. -/
def locatePlace (prog : Program) (p : Place) : CheckM Ty := do
  let t ← placeTy prog p
  let v ← lookup (splitPlace p).1
  match v.access with
  | .alias _ _ _ _ =>
    let s ← get
    if s.stale.contains v.name then
      flowThrow (CheckError.invalidatedReference p)
  | _ => pure ()
  pure t

/-- Whether the place `p` has no memory origin, given the variables in
scope: the variable it starts from is a parameter of a type that Mojo uses
by value (`byValueIn`), such as an `Int` or a `TrivialRegisterPassable`
struct, passed `read`, so that the variable is a copy, and a method's
`read self` of such a type is one too. A field of such a variable, at any
depth, is no place in memory either (#569). -/
def noMemoryOrigin (prog : Program) (vars : List VarState) (p : Place) : Bool :=
  (vars.find? (·.name == (splitPlace p).1)).any fun v =>
    v.access == .readOnly && byValueIn prog v.ty

/-- Whether a reference bound directly to `p` has the access that
`allowed` tests, including the counter case (`mutableBinding`). -/
def refAccess (vars : List VarState) (p : Place) (allowed : Access → Bool) : Bool :=
  (vars.find? (·.name == (splitPlace p).1)).any fun v =>
    mutableBinding p (allowed v.access) (v.access == .iteration)

/-- The reference that a read place gives, from the variables in scope: its
type `t`, the places it may be, and whether it may be changed. It may be
when its variable may be, through `q^.f` too, but not through an element
of a place reached through `q^` (`elementThroughTransfer`). A direct reference to the
variable of a `for` can change its slot even though the name itself
cannot be assigned to (#1029). A `ref` binding, whose `expected` is none, of a place with no memory origin is
`escapingReference` (#569); a `return` of such a place is rejected by its
function's origin or by `withinOrigin`. -/
def refOfPlace (prog : Program) (fn : Name) (p : Place) (t : Ty) (expected : Option Ty) :
    CheckM (Ty × List Place × Bool) := fun s =>
  if expected.isNone && noMemoryOrigin prog s.vars p then
    .error (CheckError.escapingReference fn)
  else
    .ok ((t, resolvePlace s.vars p, refAccess s.vars p Access.canChange), s)


/-- Reads the container that the outermost subscript of `p` indexes, with
the fields above that subscript stripped. A place that goes through no
subscript reads nothing here. -/
def readOuterIndexBase (prog : Program) : Place → CheckM Unit
  | .var _ => pure ()
  | .field p _ => readOuterIndexBase prog p
  | .index p _ => do
    let _ ← readPlace prog p
    pure ()
  | .transferred _ | .deref .. => pure ()

/-- A new range, an indexed element and the remaining length have
no memory origin. Recognize a range even among extra arguments so
the call's own error takes precedence over the binding (#239). -/
def rangeResult (prog : Program) : Expr → CheckM Bool
  | .withDrops e _ _ _ => rangeResult prog e
  | .method p "__getitem__" _ | .method p "__len__" _ => isRange (.place p)
  | .call "len" args => if builtinName prog "len" then args.anyM isRange else pure false
  | e@(.call ..) | e@(.method ..) => isRange e
  | _ => pure false
where
  isRange (e : Expr) : CheckM Bool := do pure ((← operandTy prog e).bind rangeType?).isSome

/-- A predicate on a String or its byte count gives no memory origin.
A method that fails to resolve, notably a positional access with no
unit, reports its own error first. The constructor and the conversion
to Int already have slots when bound. -/
def stringNoOrigin (prog : Program) : Expr → CheckM Bool
  | .withDrops e .. => stringNoOrigin prog e
  | .call "len" (a :: _) => do
    pure (builtinName prog "len" && (← findVar "len").isNone &&
      (← operandTy.argumentTy prog a) == some .string)
  | .call f _ => pure (stringMethod f).isSome
  | .unary .not a | .unary .truth a => do
    if (← operandTy.argumentTy prog a) == some .string then return true
    stringNoOrigin prog a
  | .binary .and a b | .binary .or a b => do
    if ← stringNoOrigin prog a then return true
    stringNoOrigin prog b
  | _ => pure false

/-- Whether a value of type `t` has no memory origin that a `ref` binding
can name when a function or an initializer returns it: `Int`, `Bool` and a
register-passable struct are returned in registers (#1594). -/
def registerValue (prog : Program) : Ty → Bool
  | .num _ | .bool => true
  | .struct s => (findStruct prog s).any passedInRegisters
  | _ => false

/-- The type, origins and mutability of the reference that `e` names, in
the function `fn`: a place, or a call that `refCall` checks as a reference,
whose releases, if any, are checked with it. A place through the element of
an `Int` has no memory origin (`escapingReference`), which the compiler
finds once it has typed the place, and, in a `return`, compared its type
with the result type `expected`, before any later error (#127). A `ref`
binding of a place with no memory origin (`refOfPlace`) is
`escapingReference` too, once the place is typed (#569), and so is a
function of the program used as a value, which lives in no memory, once
its type is compared with `expected` (#418). A new range, its indexed
element and its length behave the same way once the arguments are typed (#239).
A temporary origin argument is left out of the origins (#80). A view that a
slice gives is such a value (#1225), and a value
that inference leaves bound by `ref` is `escapingReference` when it is
register-passable (`registerValue`, #1594). A binding to a part of a value
that a call returns may change it, though the value itself may not be
changed where it is made (`valueRooted`, #1599). -/
def refTarget (prog : Program) (fn : Name) (e : Expr) (expected : Option Ty := none) :
    CheckM (Ty × List Place × Bool) := do
  match e with
  | .place p =>
    if (← intIndexed prog p) || (← rangeIndexed prog p) then
      typePlace prog p
      if let some r := expected then expect r (← placeTy prog p)
      throw (CheckError.escapingReference fn)
    checkIndices prog p
    let _ ← readOuterIndexBase prog p
    let t ← locatePlace prog p
    if isCondValue p && registerValue prog t || isView t && p matches .deref .. then
      throw (CheckError.escapingReference fn)
    let (t, origins, m) ← refOfPlace prog fn p t expected
    pure (t, origins, m || (← valueRooted prog p))
  | .funRef f => do
    let t ← funRefTy prog f
    if let some r := expected then expect r t
    throw (CheckError.escapingReference fn)
  | e => do
    if ← refCall prog e then return ← refLocated prog e
    -- These results have no memory origin. Resolve the call before
    -- diagnosing the binding, including a misfit of a storage argument.
    let shape := if let .withDrops inner .. := e then inner else e
    match shape with
    | .method p m _ =>
      if storageMethod m && ((← placeTy prog p) matches .list _) then
        let t ← checkRefCall prog id e
        if let some r := expected then expect r t
        throw (CheckError.escapingReference fn)
    | .list t _ => rejectHiddenIndex prog t
    | .callValue _ (.place p) _ => rejectHiddenBase prog p
    | _ => pure ()
    if (← rangeResult prog e) || (← stringNoOrigin prog shape) then
      let t ← typeArg prog e
      if let some r := expected then expect r t
      throw (CheckError.escapingReference fn)
    -- The bound value's own errors come before the binding's verdict on
    -- it: check the whole expression, then reject it. A register-passable
    -- value has no memory origin; any other is no reference.
    let t ← typeArg prog e (atOnce := true)
    if registerValue prog t then throw (CheckError.escapingReference fn)
    throw CheckError.notAReference

/-- The type of the reference that the returned expression `e` gives, in
the function `fn`, and the location it names once the result type is
compared; `none` when `e` is a call that returns a reference but locates
none, since an origin argument is a temporary or read late. Mojo reports
such a reference as `escapingReference` (#366), so the caller only
reports it once it has compared the result type. A place is checked as
`refTarget` checks it, which rejects one through the element of an `Int`
(#127). -/
def refReturn (prog : Program) (fn : Name) (e : Expr) (expected : Ty) :
    CheckM (Ty × Option (List Place × Bool)) := do
  match e with
  | .place _ => do
    let (t, os, m) ← refTarget prog fn e (some expected)
    pure (t, some (os, m))
  | e => do
    if ← refCall prog e then
      let t ← locateResult prog e
      if ← consumedTemp prog e then return (t, none)
      pure (t, ← locOf prog e)
    else do
      let (t, os, m) ← refTarget prog fn e (some expected)
      pure (t, some (os, m))

/-- Whether the expression `e` that a function returning a reference
returns is a value: neither a place, nor `p^`, nor a call that returns a
reference (`refCall`). The compiler checks such a value against the
result type, as any returned value, and then finds that it has no memory
origin, "value of type 'T' doesn't have a memory origin in return value"
or "cannot return reference with incompatible origin", both
`escapingReference` (#1016). -/
def valueReturn (prog : Program) : Expr → CheckM Bool
  | .place _ | .transfer _ => pure false
  | e => do pure !(← refCall prog e)

/-- Whether a returned reference to a place of shape `o` stays within the
origin `os`: `o` is a parameter that `os` names, or a part of one through
fields and elements of arrays, named or not. An element of a list has an
origin of its own, the list's interior, also through a part that is not
named. The origin of a view is that interior, `origin_of(xs[0])`, so its
elements are `interior` to it (#1225). -/
def withinOrigin (os : List Name) (interior : Bool) (o : Shape) : Bool :=
  os.contains o.1 && (interior || !o.2.contains .listElem)

/-- Whether `e` is what the optional value `self` holds (`heldPlace`), which
its members return a reference to. -/
def returnsHeld (e : Expr) : Bool := e == .place (heldPlace (.var "self"))

end MojoGrimoire.Check
