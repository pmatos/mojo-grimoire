import MojoGrimoire.Check.Places
import MojoGrimoire.Check.Quick.ResultType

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
to the bytes of a text, and without those to an element that the name of a loop stands
for: a variable that is a view of a text stands for the text itself (#1820). A type
that names the origin of the view, or of a pointer into it, leads to the bytes
(`Located.givenTo`). -/
def textSteps (prog : Program) (t : Ty) : List ShapeStep → List ShapeStep
  | [.listElem] => if t matches .list _ then [.listElem] else []
  | .listElem :: .part x :: s =>
    let rest := textSteps prog (elem t) s
    if x.startsWith eachPart then rest else .listElem :: .part x :: rest
  | .part x :: s =>
    if x.startsWith eachPart then textSteps prog (elem t) s
    -- What a loop goes through is all of the list.
    else .part x :: textSteps prog (if x.startsWith "$items" then t else .unknown) s
  | .listElem :: s => .listElem :: textSteps prog (elem t) s
  | .field f :: s => .field f :: textSteps prog ((fieldOf prog t f).toOption.getD .unknown) s
  | st :: s => st :: textSteps prog .unknown s
  | [] => []
where
  /-- The type of an element of a value of the type `t`. -/
  elem (t : Ty) : Ty := match t with
    | .list u => u
    | _ => .unknown

/-- The steps `s` without those from a list to an element that the name of a loop stands for, which has the
origin of the whole list. -/
def unlooped : List ShapeStep → List ShapeStep
  | .listElem :: .part x :: s => if x.startsWith eachPart then unlooped s else .listElem :: .part x :: unlooped s
  | .part x :: s => if x.startsWith eachPart then unlooped s else .part x :: unlooped s
  | st :: s => st :: unlooped s
  | [] => []

/-- The steps `s` to a place, where the hidden list of the pairs of a dictionary is the
dictionary itself, unless the key or the value of one pair is meant. The variable of a loop over a dictionary stands for that
list (`loopedOver?`), so its parts have the origins of parts of the dictionary (#1822). -/
def wholePairs : List OriginStep → List OriginStep
  | .field f :: .element :: .field g :: s => .field f :: .element :: .field g :: wholePairs s
  | .field f :: s => if f == entriesField then wholePairs s else .field f :: wholePairs s
  | o :: s => o :: wholePairs s
  | [] => []

/-- The origins of the variables `vars`: a variable is its own place, and a
reference the places that it is bound to. -/
def scopeOrigins (prog : Program) (vars : List VarState) : OriginEnv := fun x => do
  let v ← vars.find? (·.name == x)
  let own : PointerOrigin := .parts [⟨x, []⟩]
  match v.access with
  | .readOnly | .iteration => some ⟨v.ty, own, .reading⟩
  | .refParam => some ⟨v.ty, own, .same [x]⟩
  | .alias _ ss m temporary =>
    let kind := if m then .changing else if !ss.any (byCaller ·.1) then .reading else
      (ss.map fun (y, _) => if byCaller y then .same [y] else
        if (vars.find? (·.name == y)).any (·.access.canChange) then .changing else .reading).foldl .join .changing
    let steps (s : ShapeStep) : List OriginStep := match s with
      | .field f => [.field f]
      | .listElem => [.element]
      | .arrayElem | .intElem | .part _ => []
    let shown (y : Name) (s : List ShapeStep) : List OriginStep :=
      let root := (vars.find? (·.name == y)).map (·.ty)
      let short := unlooped s
      if !(isTextSpan v.ty || v.ty == .list textSpan) then short.flatMap steps
      else
        let text := (textSteps prog (root.getD .unknown) s).flatMap steps
        -- The bytes of a text that the name of a loop leads to (`bytesStep`).
        if short.length == s.length then text else text ++ [bytesStep prog root text]
    -- What memory that no variable holds has there is no place.
    if ss.isEmpty && !temporary then some ⟨v.ty, .untracked, kind⟩ else
    some ⟨v.ty, .of (ss.map fun (y, s) => ⟨y, wholePairs (shown y s)⟩), kind⟩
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
  let given := (((argTyAt prog (scopeOrigins prog vars) prm a).map (bindOpen prm.ty)).getD []).flatMap fun (x, o, k) =>
    (os.filter (·.root == x)).map fun part => (o.places.map (fun q => part.below q.place), k == .changing && part.canChange? != some false)
  (given.flatMap (·.1), given.all (·.2))

/-- What the receiver in the place `p` of a method whose result has the origin
`os` gives to it (`openedPlaces`): the places that the origin parameters of its
struct name, and whether they may be changed through it. -/
def openedSelf (prog : Program) (os : List OriginPart) (self : Option Param) (p : Place) : CheckM (List Place × Bool) := do
  let vars := (← get).vars
  pure ((self.map fun s => openedPlaces prog os s (.place p) vars).getD ([], true))

/-- The signature `sig` as a call that passes `args`, with the receiver
`self`, meets it (`Signature.settled`). -/
def settledSig (prog : Program) (sig : Signature) (self : Option Place) (args : List Expr) :
    CheckM Signature := do
  pure (sig.settled prog (scopeOrigins prog (← get).vars) self args)

/-- The type `t` of what the call `e` gives, once each origin in it is that of
what the call passes (`MojoGrimoire.Check.exprTyAt`). -/
def settledResult (prog : Program) (e : Expr) (t : Option Ty) : CheckM (Option Ty) := do
  if t.any holdsPointer then pure ((exprTyAt prog (scopeOrigins prog (← get).vars) e).orElse fun _ => t)
  else pure t

/-- The type that the elements `es` of a literal share, the first of the type
`t`: for pointers, that of one that may point to what any of them does. Structs
that hold pointers have one type only when their origins agree. -/
def sharedPointer (prog : Program) (t : Ty) (es : List Expr) : CheckM Ty := do
  let env := scopeOrigins prog (← get).vars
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
    unless pointerOnly callee do requirePointers v p true
  else
    requireInit v p
    requirePointers v p true
  pure t

/-- Rejects the read of the target of a pointer of type `t` that its method
`m` names, when the target is gone. -/
def readTarget (t : Ty) (m : Name) (asRef : Bool) : CheckM Unit := do
  if !asRef && isPointer t && pointeeMethod m then requireTargets t true

end MojoGrimoire.Check
