import MojoGrimoire.Check.Places
import MojoGrimoire.Check.PointerPlaces

/-!
What the checker knows of the origins of the variables in scope, and the
places that a pointer names (#1822).
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- Whether a variable held this way may be changed: assigned to, or passed
`mut`. -/
def Access.canChange : Access → Bool
  | .readOnly | .refParam | .iteration => false
  | .alias _ _ m _ => m
  | _ => true

/-- The steps `s` from a value of the type `t` without the last one, which leads
to the bytes of a text: a view of a text has the origin of the text, as its
`unsafe_ptr` does (#1820). -/
def textSteps (t : Ty) : List ShapeStep → List ShapeStep
  | [.listElem] => if t matches .list _ then [.listElem] else []
  | .listElem :: s => .listElem :: textSteps (match t with | .list u => u | _ => .unknown) s
  | st :: s => st :: textSteps .unknown s
  | [] => []

/-- The origins of the variables `vars`: a variable is its own place, and a
reference the places that it is bound to. -/
def scopeOrigins (vars : List VarState) : OriginEnv := fun x => do
  let v ← vars.find? (·.name == x)
  let own : PointerOrigin := .parts [⟨x, []⟩]
  match v.access with
  | .readOnly | .iteration => some ⟨v.ty, own, .reading⟩
  | .refParam => some ⟨v.ty, own, .same [x]⟩
  | .alias _ ss m _ =>
    let kind := if m then .changing else if !ss.any (byCaller ·.1) then .reading else
      (ss.map fun (y, _) => if byCaller y then .same [y] else
        if (vars.find? (·.name == y)).any (·.access.canChange) then .changing else .reading).foldl .join .changing
    let steps (s : ShapeStep) : List OriginStep := match s with
      | .field f => [.field f]
      | .listElem => [.element]
      | .arrayElem | .intElem | .part _ => []
    let shown (y : Name) (s : List ShapeStep) : List ShapeStep :=
      if isTextSpan v.ty || v.ty == .list textSpan || isTextIter v.ty then
        textSteps ((vars.find? (·.name == y)).elim .unknown (·.ty)) s
      else s
    some ⟨v.ty, .of (ss.map fun (y, s) => ⟨y, (shown y s).flatMap steps⟩), kind⟩
  | _ => some ⟨v.ty, own, .changing⟩
where
  /-- Whether the caller decides whether the variable `y` may change. -/
  byCaller (y : Name) : Bool := vars.any fun w => w.name == y && w.access == .refParam

/-- What the argument `a`, passed to the parameter `prm`, gives to an origin
`os` that names an origin parameter or `p.origin`: the places that the pointers in
it point to, and whether each lets them change (#1822). -/
def openedPlaces (prog : Program) (os : List OriginPart) (prm : Param) (a : Expr) (vars : List VarState) :
    List Place × Bool :=
  if !holdsPointer prm.ty || !os.any (isOpenRoot ·.root) then ([], true) else
  let given := (((exprTyAt prog (scopeOrigins vars) a).map (bindOpen prm.ty)).getD []).flatMap fun (x, o, k) =>
    (os.filter (·.root == x)).map fun part => (o.places.map (fun q => part.below q.place), k == .changing && part.canChange? != some false)
  (given.flatMap (·.1), given.all (·.2))

/-- What the receiver in the place `p` of a method whose result has the origin
`os` gives to it (`openedPlaces`): the places that the origin parameters of its
struct name, and whether they may be changed through it. -/
def openedSelf (prog : Program) (os : List OriginPart) (self : Option Param) (p : Place) : CheckM (List Place × Bool) := do
  let vars := (← get).vars
  pure ((self.map fun s => openedPlaces prog os s (.place p) vars).getD ([], true))

/-- The shapes that the pointers in a value of type `t` need to stay
(`originShapes`): a pointer to the bytes of a text, whose origin is that of the
text, leads into it as one to an element of a list does (#1820). -/
def neededShapes (prog : Program) (t : Ty) : CheckM (List Shape) :=
  (originParts t).mapM fun q => do
    let (x, s) := q.shape
    if pointsToByte t && (← tryCatch (placeTy prog q.place) fun _ => pure .unknown) == .string then
      pure (x, s ++ [.listElem])
    else pure (x, s)
where
  /-- Whether `t` is a pointer to a byte, or a value that holds one. -/
  pointsToByte : Ty → Bool
    | .listIter t (.pointer ..) => t == .num (.int .uint8) || pointsToByte t
    | .list t | .array t _ | .listIter t _ => pointsToByte t
    | _ => false

/-- The signature `sig` as a call that passes `args`, with the receiver
`self`, meets it (`Signature.settled`). -/
def settledSig (prog : Program) (sig : Signature) (self : Option Place) (args : List Expr) :
    CheckM Signature := do
  pure (sig.settled prog (scopeOrigins (← get).vars) self args)

/-- The type `t` of what the call `e` gives, once each origin in it is that of
what the call passes (`MojoGrimoire.Check.exprTyAt`). -/
def settledResult (prog : Program) (e : Expr) (t : Option Ty) : CheckM (Option Ty) := do
  if t.any holdsPointer then pure ((exprTyAt prog (scopeOrigins (← get).vars) e).orElse fun _ => t)
  else pure t

/-- The type that the elements `es` of a literal share, the first of the type
`t`: for pointers, that of one that may point to what any of them does. Structs
that hold pointers have one type only when their origins agree. -/
def sharedPointer (prog : Program) (t : Ty) (es : List Expr) : CheckM Ty := do
  let env := scopeOrigins (← get).vars
  if isPointer t then return (elemTyAt prog env es).getD t
  if holdsPointer t && t matches .struct _ then
    if let some u := (es.filterMap (exprTyAt prog env)).find? (· != t) then throw (.typeMismatch t u)
  pure t

/-- Rejects the elements `es` of a literal, pointers of the type `t` that they
share, when they may change what they point to: each may then change what
another points to. -/
def checkSharedAccess (t : Ty) (es : List Expr) : CheckM Unit := do
  let held := match t with
    | .listIter _ (.pointer k o) | .listIter _ (.held k o) => [(k, o)]
    | .struct s => (heldParts s).2
    | _ => []
  if let some p := held.findSome? fun (k, o) => if k == .changing then o.places.head? else none then
    if es.length ≥ 2 then throw (.argumentExclusivity p.place)

/-- The places that the method `m` of a pointer of type `t` may give, and
whether they may be changed through it; none for any other method. -/
def pointeesOf (m : Name) (t : Ty) : Option (List Place × Bool) := do
  guard (pointeeMethod m)
  let (_, k, o) ← pointerTy? t
  return (((pointedPlaces t o).filter (·.root != consumedRoot)).map (·.place), k == .changing)

/-- The places that the method `m` of a pointer in the place `p` may give
(`pointeesOf`). -/
def pointees (prog : Program) (p : Place) (m : Name) : CheckM (Option (List Place × Bool)) :=
  tryCatch (do pure (pointeesOf m (← placeTy prog p))) fun _ => pure none

/-- The type `t` written before the pointer `e`, which has the type `u`, when
`e` can be made one of that type (`pointerGiven`). A cast of the origin
leaves as it was whether the pointer may change its target. -/
def givenPointer (t u : Ty) (e : Expr) : CheckM Ty := do
  if e matches .method _ "unsafe_origin_cast" _ && (pointerTy? t).map (·.2.1) != (pointerTy? u).map (·.2.1) then
    throw (.typeMismatch t u)
  unless pointerGiven t u do throw (.noMatchingInit t)
  pure t

/-- Reads the place `p` as the argument or the receiver of a call of
`callee`: the call may reach the targets of the pointers in it, but for the
methods of a pointer, which read only the pointer, and those that name its
target, whose use of it is checked where the place is used. -/
def readPassed (prog : Program) (callee : Name) (p : Place) : CheckM Ty := do
  let t ← placeTy prog p
  if !holdsPointer t then return ← readPlace prog p
  let v ← lookup (splitPlace p).1
  if isPointer t && pointeeMethod callee then
    requireInit v p
    requireFresh v p
    -- A struct with other pointers beside this one is used as a whole.
    if v.ty matches .struct _ then
      let others := (originParts v.ty).filter (!(originParts t).contains ·)
      requireTargets (.listIter .unknown (.pointer .reading (.parts others))) false
    -- What a call took over is gone.
    if (originParts t).any (·.root == consumedRoot) then flowThrow (.uninitializedUse p)
  else if (pointerMethod .int (.pointer .changing .any) callee 1).isSome then
    discard (readPlace prog p)
  else
    requireInit v p
    requirePointers v p true
  pure t

/-- Rejects the read of the target of a pointer of type `t` that its method
`m` names, when the target is gone. -/
def readTarget (t : Ty) (m : Name) (asRef : Bool) : CheckM Unit := do
  if !asRef && isPointer t && pointeeMethod m then requireTargets t true

end MojoGrimoire.Check
