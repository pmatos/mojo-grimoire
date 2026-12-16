import MojoGrimoire.Check.Expr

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

/-- Whether the test `e` has an error that the compiler reports as it types
`e`, before `e` is no reference: an operand of `not`, `and` or `or`, at
any depth of them, that is a call whose callee's resolution fails
(`calleeResolution`), such as the `__bool__` of a struct of the wrong
number of operands, a method called on a place whose resolution fails, or
a place of a struct whose `__bool__` has such an error (`structMisfit`,
#231). So is a call that two overloads fit equally well, which reports
`ambiguousCall` (#761). The left operand of `and` or `or` is looked at
first, and the right one only when the left has no such error, as the
compiler types them. -/
def testMisfit (prog : Program) : Expr → CheckM Bool
  | .call f _ => do pure (calleeResolution prog (← get).resolved f matches .error _ || isAmbiguousName f)
  | .method p m _ => do pure ((structMisfit prog (← get).resolved (← placeTy prog p) m).isSome || isAmbiguousName m)
  | .place p => do pure (structMisfit prog (← get).resolved (← placeTy prog p) "__bool__").isSome
  | .unary .not a | .withDrops a _ _ _ => testMisfit prog a
  | .binary op a b => do
    if op == .and || op == .or then do
      if ← testMisfit prog a then pure true else testMisfit prog b
    else pure false
  | _ => pure false

/-- Whether the call `e` is checked as a reference: a call of a function or
method that returns one. A call of a name that a variable in scope hides
is checked as a call, which rejects it (#176). So is a call whose
callee's resolution fails, such as an operator method of the wrong number
of operands, which reports that before the missing origin (#231), a
method that the receiver's type lacks, such as a
call of a field (#196), and a method called with another number of
arguments than it takes, such as `xs.copy(1)` (#410). So is a test with
`not`, `and` or `or` whose resolution fails (`testMisfit`). So is a call
that two overloads fit equally well, which reports `ambiguousCall` after
its arguments' own errors (#761). A call with releases
around it (`withDrops`), which elaboration makes when a value dies at the
call, is checked as the call is, at any depth of releases (#38). Any other
expression is no reference. -/
def refCall (prog : Program) : Expr → CheckM Bool
  | .call f _ => do
    if (← findVar f).isSome || misfit (← get).resolved f || isAmbiguousName f then return true
    pure (callSig prog f matches .ok ⟨_, _, _, some _, _⟩)
  | .method p m args => do
    let t ← placeTy prog p
    if (structMisfit prog (← get).resolved t m).isSome then return true
    match methodSig prog t m args.length with
    | .ok ⟨_, _, _, some _, _⟩ | .error _ => pure true
    | .ok sig => pure (sig.params.length != args.length)
  | .withDrops e _ _ _ => refCall prog e
  | e@(.unary .not _) | e@(.binary .and _ _) | e@(.binary .or _ _) => testMisfit prog e
  | _ => pure false
where
  /-- Whether the resolution of the callee of `f` fails, which the call
  reports before it has no memory origin (`calleeResolution`). -/
  misfit (resolved : List Name) (f : Name) : Bool := calleeResolution prog resolved f matches .error _

/-- Check only the outer call as a location. Its ordinary argument checks
still read references. The projection changes the final result check of a
resolved call. With the identity projection this is exactly the ordinary
reference check (`checkRefCall_id`). -/
def checkRefCall (prog : Program) (project : Signature → Signature) : Expr → CheckM Ty
  | .call f args => match callSig prog f with
    | .error _ => checkExprAs prog true (.call f args)
    | .ok sig => do
      if let .place p :: rest := args then
        resolveCallee prog f (typePlace prog p)
        typeFirst prog f (typePlace prog p) (rest.attach.map fun ⟨a, _⟩ => (a, typeArg prog a))
      else resolveCallee prog f
      requireInPlace f args
      rejectCalledVar prog f (typeArgs prog args)
      let fit := if (findStruct prog f).isSome then Fit.init (.struct f) else .call
      let locs ← locationArgs prog sig.params args
      let ks ← callOrder (ownArgs prog args)
        (lateResolution prog (← get).resolved f <|> arityMisfit fit f sig.params.length args.length) locs
        (checkArgs prog fit f .call sig.params args sig.params.length args.length)
      finishCall prog true false f (project sig) args ks
  | .method p m args => do
    checkIndices prog p
    let t ← placeTy prog p
    match listInitElem t m, args with
    | some u, [e] => do
      readInitReceiver prog p
      checkListSource prog u true e (fun p _ => checkIndices prog p) (fun a _ => typeArg prog a)
        (fun a _ asRef late => checkExprAs prog asRef a late)
    | some u, args => do
      readInitReceiver prog p
      unless args.isEmpty do rejectAfter (ownArgs prog args) (.noMatchingMethod m)
      pure (.list u)
    | none, args => do
      let sig ← resolveMethodArgs prog t m args (typeArgs prog args)
      let r ← methodCall prog true p t m args (project sig) (ownArgs prog args) fun fit =>
        checkArgs prog fit m (if t matches .struct _ then .call else .value) sig.params args sig.params.length args.length
      afterMethod prog t p m
      pure r
  | .withDrops e pre early post =>
    if e matches .call .. | .method .. then
      checkCleanup prog e false none pre (early ++ post) (fun _ => checkRefCall prog project e)
    else checkExprAs prog true (.withDrops e pre early post)
  | e => checkExprAs prog true e

/-- Only the result projection distinguishes checking a call as a location
from checking it as a borrowed operand. A single release wrapper keeps
the result. A second wrapper takes its value. -/
theorem checkRefCall_id (prog : Program) (e : Expr) :
    checkRefCall prog id e = checkExprAs prog true e := by
  induction e using checkRefCall.induct prog id with
  | case1 f args _ h => rw [checkRefCall, h]
  | case2 f sig h p rest =>
    rw [checkRefCall, h, checkExprAs.eq_7]
    simp only [h, id_eq]
  | case3 f args sig h other =>
    rw [checkRefCall, h, checkExprAs.eq_8]
    simp only [h, id_eq]
    exact other
  | case4 p m args => rw [checkRefCall, checkExprAs.eq_def]; rfl
  | case5 inner pre early post core ih =>
    cases inner <;> try contradiction
    all_goals rw [checkRefCall, ite_eq_left rfl, ih]
    all_goals conv => rhs; rw [checkExprAs.eq_def]
    all_goals rfl
  | case6 inner pre early post core =>
    rw [checkRefCall.eq_def]
    simp only [core, Bool.false_eq_true, ite_false]
  | case7 e a b c => rw [checkRefCall] <;> assumption

/-- Locating the result checks every operand and receiver as usual. The
binding takes the original origins from `locOf`, without reading them. -/
def locateResult (prog : Program) (e : Expr) : CheckM Ty :=
  checkRefCall prog (fun sig => { sig with origin := none }) e

/-- The type and origins of the reference that the call `e` returns, and
whether it may be changed: `e` is checked by reference, with its releases,
and located (`locOf`). -/
def refLocated (prog : Program) (e : Expr) : CheckM (Ty × List Place × Bool) := do
  let t ← locateResult prog e
  let some (origins, m) ← locOf prog e | throw (CheckError.notAPlace (calleeOf e))
  pure (t, origins, m)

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
  | .transferred _ => pure ()

/-- A call returning a range gives a value without a memory origin. -/
def rangeResult (prog : Program) (e : Expr) : CheckM Bool := do
  unless callForm e do return false
  pure ((← operandTy prog e).bind rangeType?).isSome

/-- The type, origins and mutability of the reference that `e` names, in
the function `fn`: a place, or a call that `refCall` checks as a reference,
whose releases, if any, are checked with it. A place through the element of
an `Int` has no memory origin (`escapingReference`), which the compiler
finds once it has typed the place, and, in a `return`, compared its type
with the result type `expected`, before any later error (#127). A `ref`
binding of a place with no memory origin (`refOfPlace`) is
`escapingReference` too, once the place is typed (#569), and so is a
function of the program used as a value, which lives in no memory, once
its type is compared with `expected` (#418). A new range also has no
memory origin, once its own arguments have been typed (#239).
A temporary origin argument is left out of the origins (#80). -/
def refTarget (prog : Program) (fn : Name) (e : Expr) (expected : Option Ty := none) :
    CheckM (Ty × List Place × Bool) := do
  match e with
  | .place p =>
    if ← intIndexed prog p then
      typePlace prog p
      if let some r := expected then expect r (← placeTy prog p)
      throw (CheckError.escapingReference fn)
    checkIndices prog p
    let _ ← readOuterIndexBase prog p
    let t ← locatePlace prog p
    refOfPlace prog fn p t expected
  | .funRef f => do
    let t ← funRefTy prog f
    if let some r := expected then expect r t
    throw (CheckError.escapingReference fn)
  | e => do
    if ← refCall prog e then return ← refLocated prog e
    -- These results have no memory origin. Resolve the call before
    -- diagnosing the binding, including a misfit of reserve's argument.
    match e with
    | .method p m _ | .withDrops (.method p m _) .. =>
      if (m == "capacity" || m == "reserve") && ((← placeTy prog p) matches .list _) then
        let t ← checkRefCall prog id e
        if let some r := expected then expect r t
        throw (CheckError.escapingReference fn)
    | _ => pure ()
    if ← rangeResult prog e then
      let t ← typeArg prog e
      if let some r := expected then expect r t
      throw (CheckError.escapingReference fn)
    checkIterator e
    throw CheckError.notAReference
where
  /-- A free iterator call that failed to resolve supplied no fresh
  slot. Report its own error first, even inside another argument. -/
  checkIterator : Expr → CheckM Unit
    | .withDrops inner .. => checkIterator inner
    | .call f args => do
      if builtinIteration prog f then
        discard (checkIteration prog f args (ownArgs prog args)
          (checkArgs prog .call f .call · args 1 1) .notAReference)
    | _ => pure ()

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

/-- Whether `e` is `None`, the value, where no variable has that name. A
function returning a reference that returns it returns a value of type
`None`, which has no memory origin (#835). -/
def noneValue : Expr → CheckM Bool
  | .place (.var "None") => do pure !((← get).vars.any (·.name == "None"))
  | _ => pure false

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
named. -/
def withinOrigin (os : List Name) (o : Shape) : Bool :=
  os.contains o.1 && !o.2.contains .listElem

end MojoGrimoire.Check
