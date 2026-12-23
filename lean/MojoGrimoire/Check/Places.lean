import MojoGrimoire.Check.State
import MojoGrimoire.Check.PreludeAttributes
import MojoGrimoire.Check.String
import MojoGrimoire.Check.RangeMethods

/-!
The checker's operations on the variables in scope and on places: finding
a variable by name and updating it, the type of a place, how a place
through a reference resolves to its origins, reading a place's value, and
the shapes that tell which references a change invalidates.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- Whether the binding named `name` in the core program has the
source name `x`. A loop counter or shadowing declaration may have
been renamed to avoid hiding an outer variable in the core. -/
def bindsSourceName (x name : Name) : Bool :=
  name == x || name.startsWith (x ++ "$shadow")

/-- The variable named `x` that is innermost in scope, if there is one. -/
def findVar (x : Name) : CheckM (Option VarState) := do
  pure ((← get).vars.find? (·.name == x))

/-- The innermost variable named `x` in scope. -/
def lookup (x : Name) : CheckM VarState := do
  let some v ← findVar x | throw (unknownName x)
  pure v

/-- Replaces the innermost variable named as `v` by `v`. -/
def setVar (v : VarState) : CheckM Unit :=
  modify fun s => { s with vars := go s.vars }
where
  /-- Replaces the first variable with `v`'s name. -/
  go : List VarState → List VarState
    | [] => []
    | w :: ws => if w.name == v.name then v :: ws else w :: go ws

/-- The type of the elements of a list or an array of type `t`. -/
def elemOf : Ty → Except CheckError Ty
  | .list t | .array t _ => pure t
  | t => throw (.notAList t)

/-- The type of an element, and whether its receiver is a range.
`Int` is a SIMD vector of width 1, whose one element, at index 0,
is the `Int` (#127). A String or literal index needs an explicit unit
(#238). Of the remaining receivers only a range has no setter. -/
def subscriptType : Ty → Except CheckError (Ty × Bool)
  | .num t => pure (.num t, false)
  | .string | .str _ => throw .ambiguousStringIndex
  | .listIter t (.view _) => pure (t, false)
  | t => match rangeType? t with
    | some r => pure (r.elem, true)
    | none => do pure (← elemOf t, false)

/-- The type of an indexed place's elements. -/
def indexedOf (t : Ty) : Except CheckError Ty :=
  Prod.fst <$> subscriptType t

/-- Checks `t[K]`, the field `f` of `p`, when `p` has the type `t`: a tuple
has no element past its last one nor below zero, which only the
instantiation of a function rejects (#1332). -/
def checkTupleIndex (prog : Program) (p : Place) (f : Name) (t : Ty) : CheckM Unit := do
  let some k := tupleIndex? f | return
  let n := (fieldNames prog t).length
  if k < 0 then instThrow (.negativeIndex (.index p (.int k)))
  else if n ≤ k.toNat then instThrow (.constantIndexOutOfBounds (.index p (.int k)))

/-- The number of elements of an indexed place of type `t` when the type
fixes it: `n` for an array, and 1 for an `Int`. -/
def fixedLength : Ty → Option Nat
  | .array _ n => some n
  | .num _ => some 1
  | _ => none

/-- The type of the field `f` of a value of type `t`. A list has the field
`_len`. Its `__init__` and `__deinit__` are methods: the only use of either
that reaches the checker without a call is as the target of an assignment,
or within one, which is `immutablePlace` of the member, as the compiler
reports it (#1222). Assignment to a range method likewise gives
`immutablePlace` (#239). A method of a String or of a literal named
without a call is `unsupportedBoundMethod`, or `ambiguousCall` when it
is overloaded (`boundTextMember`, #238), as is one of an optional value or a view, but a String's length needs a
unit. -/
def memberTy (prog : Program) (f : Name) (t : Ty) : Except CheckError Ty :=
  match t with
  | .list _ =>
    if boundListMethod f then .error (.unsupportedBoundMethod f)
    else if f == "__init__" || f == "__deinit__" then .error (.immutablePlace (.var f))
    else fieldOf prog t f
  | .string =>
    if f == "__len__" then .error .ambiguousStringLength
    else if let some err := boundTextMember false f then .error err
    else fieldOf prog t f
  | .str _ =>
    if let some err := boundTextMember true f then .error err else fieldOf prog t f
  | t =>
    if (isOptionalTy t || isView t) && (methodSig prog t f 0).isOk then
      .error (.unsupportedBoundMethod f)
    else if boundRangeMethod f && (rangeType? t).isSome then
      .error (.immutablePlace (.var f))
    else fieldOf prog t f

/-- What stands for a member in the subscript of the name of a type. -/
def typeSubscript : Name := "[]"

/-- The error of the member `m` of the type named `x` when that type lacks it
(`lackedMember`): a struct of the program, or a type of the prelude, none of
whose members is a value here. A subscript (`typeSubscript`) gives a type its
parameters, which these have none of; a trait takes none at all (#1597). A
function has no members and no parameters either, and one of several of a name
is `ambiguousCall`. -/
def lackedError? (prog : Program) (x m : Name) : Option CheckError :=
  if isModuleName x then some (if m == typeSubscript then .notAList (.struct x) else .unknownAttribute x m)
  else if (findFun prog x).isSome then
    some (if overloadedFun prog x then .ambiguousCall x
      else if m == typeSubscript then .arityMismatch x 0 1 else .unknownAttribute x m)
  else if m == typeSubscript then
    if (findStruct prog x).any (·.trait) then some (.notAList (.struct x))
    else if (findStruct prog x).isSome || namedTy x != .struct x
    then some (.arityMismatch x 0 1) else none
  else match findStruct prog x with
  | some sd => if hasMember sd m then none else some (lackedMember x m)
  | none => if preludeTypes.contains x then some (.unknownAttribute x m) else none

/-- Rejects the member `m` of the place `p` when `p` is the name of a type,
with no variable in scope of that name, and the type lacks `m`
(`lackedError?`, #1037). A member that a struct has is left to the lookup
of `p`, which reports `unknownVariable`. -/
def rejectLackedMember (prog : Program) (p : Place) (m : Name) : CheckM Unit := do
  if let .var x := p then
    if (← findVar x).isNone then
      if let some err := lackedError? prog x m then throw err

/-- The check of a lacked member, by the form of the place: only a name that
no variable in scope has, of a type that lacks the member, fails it. -/
theorem rejectLackedMember_run (prog : Program) (p : Place) (m : Name) (s : State) :
    (rejectLackedMember prog p m).run s = match p with
      | .var x =>
        match if (s.vars.find? (·.name == x)).isNone then lackedError? prog x m else none with
        | some err => .error err
        | none => .ok ((), s)
      | _ => .ok ((), s) := by
  cases p with
  | var x =>
    unfold rejectLackedMember
    simp only
    rw [StateT.run_bind, show (findVar x).run s = .ok (s.vars.find? (·.name == x), s) from rfl]
    cases s.vars.find? (·.name == x) with
    | some v => rfl
    | none =>
      generalize lackedError? prog x m = lacked
      cases lacked <;> rfl
  | field _ _ | index _ _ | transferred _ | deref _ _ => rfl

/-- The check of a lacked member changes nothing. -/
theorem rejectLackedMember_readOnly (prog : Program) (p : Place) (m : Name) (s out : State) (u : Unit)
    (ok : (rejectLackedMember prog p m).run s = .ok (u, out)) : out = s := by
  rw [rejectLackedMember_run] at ok
  split at ok
  · split at ok <;> cases ok
    rfl
  · cases ok; rfl

/-- The type of a place, given the variables in scope. -/
def placeTy (prog : Program) : Place → CheckM Ty
  | .var x | .deref x _ => do pure (← lookup x).ty
  | .field p f => do rejectLackedMember prog p f; liftM (memberTy prog f (← placeTy prog p))
  | .index p _ => do liftM (indexedOf (← placeTy prog p))
  | .transferred p => placeTy prog p
where
  /-- Lifts a result of the program's tables into the checker. -/
  liftM {α : Type} (r : Except CheckError α) : CheckM α := StateT.lift r

/-- Types the field `f` of `p`, given `typing`, which types `p`. A member
that the struct named `p` lacks comes before `p` is typed
(`rejectLackedMember`). -/
def typeField (prog : Program) (p : Place) (f : Name) (typing : CheckM Unit) : CheckM Unit := do
  rejectLackedMember prog p f
  typing
  let _ ← placeTy prog (.field p f)

/-- The place `p` with the variable it starts from replaced by the place
`o`. -/
def rebase (o : Place) : Place → Place
  | .var _ | .deref .. => o
  | .field p f => .field (rebase o p) f
  | .index p i => .index (rebase o p) i
  | .transferred p => .transferred (rebase o p)

/-- The places that the place `p` may be, given the variables `vars`: for a
place reached through a reference, the same place in each of its origins,
or `p` itself. -/
def resolvePlace (vars : List VarState) (p : Place) : List Place :=
  match vars.find? (·.name == (splitPlace p).1) with
  | some ⟨_, _, .alias os _ _ _, _, _, _, _, _⟩ => os.map (rebase · p)
  | _ => [p]

/-- Copying an iterator from an array keeps the list origin but no
reference to the array. Binding a reference to the array or to its
element still requires the array's own storage (`resolvePlace`). -/
def iteratorOrigins (vars : List VarState) (p : Place) : List Place :=
  (resolvePlace vars p).flatMap fun q =>
    match vars.find? (·.name == (splitPlace q).1) with
    | some ⟨_, _, .iteratorArray os, _, _, _, _, _⟩ => os
    | _ => [q]

/-- Whether a declaration owns an array of borrowed list iterators. -/
def iteratorArray : Ty → Bool
  | .array (.listIter _ k) _ => k != .consuming
  | .array t _ => iteratorArray t
  | _ => false

/-- Sources of the borrowed iterators stored by an inferred array
literal, or of a copy or transfer of that array. The list origin is a
parameter of the element type and is shared by every element. -/
def iteratorSources : Expr → List Place
  | .place p | .copy p | .transfer p | .method p _ _ => [p]
  | .temp _ e | .withDrops e _ _ _ => iteratorSources e
  | .list _ es => es.attach.flatMap fun ⟨e, _⟩ => iteratorSources e
  | _ => []

/-- A literal of borrowed iterators requires a single origin. Two
references to the same list in the literal overlap at construction. -/
def iteratorArrayAccess (t : Ty) (e : Expr) : CheckM Access := do
  let vars := (← get).vars
  match iteratorSources e with
  | [] => pure .owned
  | p :: ps =>
    let os := iteratorOrigins vars p
    if ps.any fun q => iteratorOrigins vars q != os then throw (.typeMismatch t t)
    unless ps.isEmpty do throw (.argumentExclusivity p)
    pure (.iteratorArray os)

/-- The shape of the place `p`. A place reached through a reference into a
part of an origin, taken as the same path in the origin, may name fields
that the origin lacks (`resolvePlace`, #1395): its fields are steps by name,
and an element below one is an element of a list, as the compiler takes
it. -/
def shapeOf (prog : Program) : Place → CheckM Shape
  | .var x | .deref x _ => pure (x, [])
  | .field p f => do
    let (x, steps) ← shapeOf prog p
    pure (x, steps ++ [.field f])
  | .index p _ => do
    let (x, steps) ← shapeOf prog p
    let step ← tryCatch (do
      pure (match ← placeTy prog p with
        | .list _ | .string => ShapeStep.listElem
        | .num _ => .intElem
        | _ => .arrayElem)) fun _ => pure .listElem
    pure (x, steps ++ [step])
  | .transferred p => shapeOf prog p

/-- Whether the place `p` goes through the element of an `Int`, which the
compiler reads with `__getitem__` and writes with `__setitem__`: a value
with no memory origin, which no reference may point into (#127). A place
that cannot be typed is left to the checking that reports its error. -/
def intIndexed (prog : Program) (p : Place) : CheckM Bool :=
  tryCatch (do pure ((← shapeOf prog p).2.contains .intElem)) fun _ => pure false

/-- The steps `ss` with the elements of arrays left out: an array keeps
its elements in place, so the compiler names an element of an array by
the array's own path. A path below a reference into a part of an origin,
taken by name in the origin, may hold an array where the origin holds a
list (#1395). -/
def inPlace (ss : List ShapeStep) : List ShapeStep :=
  ss.filter (· != .arrayElem)

/-- The receiver of the final index when the place is a range
element or one of its lanes. Keep the receiver's type for the order
of errors on assignment. Leave errors to the ordinary check of the
indices, as in `intIndexed`. -/
def rangeIndexBase (prog : Program) (p : Place) : CheckM (Option Ty) := do
  unless p matches .index .. | .transferred _ do return none
  tryCatch (do pure (← indexed p).2) fun _ => pure none
where
  /-- Carry the receiver type through the trailing indices once. -/
  indexed : Place → CheckM (Ty × Option Ty)
    | .index q _ => do
      let (t, base) ← indexed q
      let (u, range) ← StateT.lift (subscriptType t)
      pure (u, if range || base.isSome then some t else none)
    | .transferred q => indexed q
    | q => do pure (← placeTy prog q, none)

/-- Neither a range element nor an integer lane of it is writable. -/
def rangeIndexed (prog : Program) (p : Place) : CheckM Bool := do
  pure (← rangeIndexBase prog p).isSome

/-- The steps `ts` with the fields and elements of arrays at their start
left out. -/
def dropFields : List ShapeStep → List ShapeStep
  | .field _ :: ts | .arrayElem :: ts => dropFields ts
  | ts => ts

/-- The steps `ss` with each part that a reference returned by a call
points to (`ShapeStep.part`) taken as its whole origin: the part, and the
fields and elements of arrays after it, left out. -/
def wholeOrigin (ss : List ShapeStep) : List ShapeStep :=
  go false ss
where
  go : Bool → List ShapeStep → List ShapeStep
    | _, [] => []
    | _, .part _ :: ts => go true ts
    | true, .field _ :: ts | true, .arrayElem :: ts => go true ts
    | _, t :: ts => t :: go false ts

/-- The steps `ts` and each end of them that leaves out only fields,
elements of arrays and parts that references returned by calls point to
(`ShapeStep.part`): what may follow such a part, which is a path of fields
and elements of arrays. -/
def fieldEnds : List ShapeStep → List (List ShapeStep)
  | t :: ts =>
    if t matches .field _ | .arrayElem | .part _ then (t :: ts) :: fieldEnds ts else [t :: ts]
  | [] => [[]]

/-- The steps left of `b` once the steps `a` name a part of it, for each
way that `a` may do so: none when `a` names no part of `b`. A place reached
through a reference that a call returned (`ShapeStep.part`) lies in a part
of its origins that only the callee knows, a path of fields and elements
of arrays. Against a place not reached through that same reference, the
fields that follow the part are in it too, and it may be any such path of
the other steps, or one that ends inside the other part. Two places reached through
the same reference compare by their steps below it. -/
def stepRests (a b : List ShapeStep) : List (List ShapeStep) :=
  go (a.length + b.length + 1) a b
where
  /-- Matches `a` against `b`. Every call below takes steps whose lengths
  add up to less, so the bound `n`, more than that sum, is never reached. -/
  go : Nat → List ShapeStep → List ShapeStep → List (List ShapeStep)
    | 0, _, _ => []
    | _ + 1, [], b => [b]
    | n + 1, .part r :: a, .part s :: b =>
      if r == s then go n a b
      else (fieldEnds (.part s :: b)).flatMap (go n (dropFields a))
    | n + 1, .part _ :: a, b => (fieldEnds b).flatMap (go n (dropFields a))
    | n + 1, t :: a, .part _ :: b => (fieldEnds (t :: a)).flatMap fun a' => go n a' (dropFields b)
    | _ + 1, _ :: _, [] => []
    | n + 1, t :: a, u :: b => if t == u then go n a b else []

/-- Whether the place `p` is reached through the part that a reference
returned by a call points to (`ShapeStep.part`), given the variables `vars`. -/
def throughPart (vars : List VarState) (p : Place) : Bool :=
  match vars.find? (·.name == (splitPlace p).1) with
  | some ⟨_, _, .alias _ ss _ _, _, _, _, _, _⟩ => ss.any fun s => s.2.any (· matches .part _)
  | _ => false

/-- Whether changing the place of shape `m` as a whole invalidates a
reference into the place of shape `o`: `o` is inside an element of a list
that `m` holds, the elements of arrays left out of both (`inPlace`). A
part that a reference returned by a call points to may be any part of its
origins, so a change of any part of them invalidates a reference into an
element of a list below it (`stepRests`, #1404). -/
def invalidates (m o : Shape) : Bool :=
  m.1 == o.1 && (stepRests (inPlace m.2) (inPlace o.2)).any (·.contains .listElem)

/-- The shapes of the places that the place `p` may be: through a
reference bound with `ref`, the shapes of what it points to, each
followed by the steps of `p` below the reference, which its own type
gives; otherwise the shape of `p`. A subscript of a reference that a call
returns into a part of its origin is so an element of a list when the
reference is a list, as the compiler reads it (#1395). -/
def placeShapes (prog : Program) (p : Place) : CheckM (List Shape) := do
  let (_, steps) ← shapeOf prog p
  match (← get).vars.find? (·.name == (splitPlace p).1) with
  | some ⟨_, _, .alias _ ss _ _, _, _, _, _, _⟩ => pure (ss.map fun (x, s) => (x, s ++ steps))
  | _ => pure [((splitPlace p).1, steps)]

/-- Rejects unless the place `p` of the variable `v` is initialized, with no
part moved out or built from its fields at or below it: a part moved out
and refilled one sub-field at a time is still not whole, nor is one built
field by field. -/
def requireInit (v : VarState) (p : Place) : CheckM Unit := do
  let q := (splitPlace p).2
  unless initialized v.uninit q && !(v.moved ++ v.pieces).any (q.isPrefixOf ·) do
    flowThrow (CheckError.uninitializedUse p)

/-- The longest prefix of the place `p` that has a type: `p` itself, or,
for a place below a reference into a part of an origin, taken as the same
path in the origin (`resolvePlace`), the part of the origin that the path
reaches before it names a field the origin lacks. The compiler reads that
prefix (#1395). -/
def typedPrefix (prog : Program) (p : Place) : CheckM Place :=
  tryCatch (do let _ ← placeTy prog p; pure p) fun _ =>
    match p with
    | .field q _ | .index q _ | .transferred q => typedPrefix prog q
    | .var _ | .deref .. => pure p

/-- Rejects unless the place `p` may be read: initialized, and, through a
reference, the reference still valid and the same place in every place it
may point into initialized (`readPlace`). In an origin, that place is its
longest prefix with a type (`typedPrefix`): through a reference into a part
of an origin, the path below it is the same in the origin, by name, and
the compiler reads as much of it as the origin has (#1395). -/
def requireReadable (prog : Program) (p : Place) : CheckM Unit := do
  let v ← lookup (splitPlace p).1
  match v.access with
  | .iteratorArray os =>
    requireInit v p
    for o in os do requireInit (← lookup (splitPlace o).1) o
  | .alias os _ _ _ =>
    if v.ty matches .listIter .. then requireInit v p
    let s ← get
    if s.stale.contains v.name then
      flowThrow (CheckError.invalidatedReference p)
    for o in os.map (rebase · p) do
      let o ← typedPrefix prog o
      let target ← lookup (splitPlace o).1
      requireInit target o
      if let .iteratorArray sources := target.access then
        for source in sources do requireInit (← lookup (splitPlace source).1) source
  | _ => requireInit v p

/-- The type of a place that is initialized, so that its value may be read;
it rejects a use of a part that is uninitialized. A place reached through a
reference needs the reference still valid, and the same place in every
place it may point into initialized, so that a reference to a value whose
other parts died or were moved out still reads the parts that remain
(#917). -/
def readPlace (prog : Program) (p : Place) : CheckM Ty := do
  let t ← placeTy prog p
  requireReadable prog p
  pure t

end MojoGrimoire.Check
