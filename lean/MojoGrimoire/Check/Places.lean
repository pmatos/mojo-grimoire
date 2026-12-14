import MojoGrimoire.Check.State
import MojoGrimoire.Check.PreludeAttributes

/-!
The checker's operations on the variables in scope and on places: finding
a variable by name and updating it, the type of a place, how a place
through a reference resolves to its origins, reading a place's value, and
the shapes that tell which references a change invalidates.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The variable named `x` that is innermost in scope, if there is one. -/
def findVar (x : Name) : CheckM (Option VarState) := do
  pure ((← get).vars.find? (·.name == x))

/-- The variable named `x` that is innermost in scope. -/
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

/-- The type of the elements of an indexed place of type `t`: those of a
list or an array, or an `Int` itself. `Int` is a SIMD vector of width 1,
whose one element, at index 0, is the `Int` (#127). -/
def indexedOf : Ty → Except CheckError Ty
  | .int => pure .int
  | t => elemOf t

/-- The number of elements of an indexed place of type `t` when the type
fixes it: `n` for an array, and 1 for an `Int`. -/
def fixedLength : Ty → Option Nat
  | .array _ n => some n
  | .int => some 1
  | _ => none

/-- The type of the field `f` of a value of type `t`. A list has no field,
and its `__init__` and `__deinit__` are methods: the only use of either
that reaches the checker without a call is as the target of an assignment,
or within one, which is `immutablePlace` of the member, as the compiler
reports it (#1222). -/
def memberTy (prog : Program) (f : Name) (t : Ty) : Except CheckError Ty :=
  match t with
  | .list _ =>
    if f == "__init__" || f == "__deinit__" then .error (.immutablePlace (.var f))
    else fieldOf prog t f
  | t => fieldOf prog t f

/-- Rejects the member `m` of the place `p` when `p` is the name of a struct,
with no variable in scope of that name, and the struct lacks `m`
(`lackedMember`, #1037). A member that the struct has is left to the lookup
of `p`, which reports `unknownVariable`. -/
def rejectLackedMember (prog : Program) (p : Place) (m : Name) : CheckM Unit := do
  if let .var x := p then
    if (← findVar x).isNone then
      if let some sd := findStruct prog x then
        unless hasMember sd m do throw (lackedMember x m)

/-- The check of a lacked member, by the form of the place: only a name that
no variable in scope has, of a struct that lacks the member, fails it. -/
theorem rejectLackedMember_run (prog : Program) (p : Place) (m : Name) (s : State) :
    (rejectLackedMember prog p m).run s = match p with
      | .var x =>
        if (s.vars.find? (·.name == x)).isNone && (findStruct prog x).any (!hasMember · m)
        then .error (lackedMember x m) else .ok ((), s)
      | _ => .ok ((), s) := by
  cases p with
  | var x =>
    unfold rejectLackedMember
    simp only
    rw [StateT.run_bind, show (findVar x).run s = .ok (s.vars.find? (·.name == x), s) from rfl]
    cases s.vars.find? (·.name == x) with
    | some v => rfl
    | none =>
      cases hs : findStruct prog x with
      | none => rfl
      | some sd =>
        change StateT.run (if hasMember sd m then pure () else throw (lackedMember x m) : CheckM Unit) s =
          if (!hasMember sd m) = true then Except.error (lackedMember x m) else Except.ok ((), s)
        cases hasMember sd m <;> rfl
  | field _ _ | index _ _ | transferred _ => rfl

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
  | .var x => do pure (← lookup x).ty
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
  | .var _ => o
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

/-- The shape of the place `p`. -/
def shapeOf (prog : Program) : Place → CheckM Shape
  | .var x => pure (x, [])
  | .field p f => do
    let (x, steps) ← shapeOf prog p
    pure (x, steps ++ [.field f])
  | .index p _ => do
    let (x, steps) ← shapeOf prog p
    let step := match ← placeTy prog p with
      | .list _ => ShapeStep.listElem
      | .int => .intElem
      | _ => .arrayElem
    pure (x, steps ++ [step])
  | .transferred p => shapeOf prog p

/-- Whether the place `p` goes through the element of an `Int`, which the
compiler reads with `__getitem__` and writes with `__setitem__`: a value
with no memory origin, which no reference may point into (#127). A place
that cannot be typed is left to the checking that reports its error. -/
def intIndexed (prog : Program) (p : Place) : CheckM Bool :=
  tryCatch (do pure ((← shapeOf prog p).2.contains .intElem)) fun _ => pure false

/-- Whether changing the place of shape `m` as a whole invalidates a
reference into the place of shape `o`: `o` is inside an element of a list
that `m` holds. -/
def invalidates (m o : Shape) : Bool :=
  m.1 == o.1 && m.2.isPrefixOf o.2 && (o.2.drop m.2.length).contains .listElem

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

/-- The shape of a change of the place of shape `m`: a change of a whole
part of an origin that is not named changes the origin, so that last
step is left out. A change below such a part keeps its steps: changing
an element of a list that the part is changes only that element. -/
def changeShape (m : Shape) : Shape :=
  if m.2.getLast? == some .part then (m.1, m.2.dropLast) else m

/-- The shapes of what a reference bound to `e`, of type `t`, points to,
with `origins` its origins: those of the place `e` is (`placeShapes`),
and for a call those of its origins, each followed by a part that is not
named when its type is not `t`. A place that cannot be typed has no
shape: its error is reported elsewhere. -/
def targetShapes (prog : Program) (e : Expr) (t : Ty) (origins : List Place) :
    CheckM (List Shape) :=
  match e with
  | .place p | .transfer p => tryCatch (placeShapes prog p) fun _ => pure []
  | .withDrops e _ _ _ => targetShapes prog e t origins
  | _ => origins.filterMapM fun o => tryCatch (do
      let (x, s) ← shapeOf prog o
      let part := if (← placeTy prog o) == t then [] else [ShapeStep.part]
      pure (some (x, s ++ part))) fun _ => pure none

/-- Rejects unless the place `p` of the variable `v` is initialized, with no
part moved out or built from its fields at or below it: a part moved out
and refilled one sub-field at a time is still not whole, nor is one built
field by field. -/
def requireInit (v : VarState) (p : Place) : CheckM Unit := do
  let q := (splitPlace p).2
  unless initialized v.uninit q && !(v.moved ++ v.pieces).any (q.isPrefixOf ·) do
    flowThrow (CheckError.uninitializedUse p)

/-- The type of a place that is initialized, so that its value may be read;
it rejects a use of a part that is uninitialized. A place reached through a
reference needs the reference still valid, and the same place in every
place it may point into initialized, so that a reference to a value whose
other parts died or were moved out still reads the parts that remain
(#917). -/
def readPlace (prog : Program) (p : Place) : CheckM Ty := do
  let t ← placeTy prog p
  let v ← lookup (splitPlace p).1
  match v.access with
  | .alias os _ _ _ =>
    let s ← get
    if s.stale.contains v.name then
      flowThrow (CheckError.invalidatedReference p)
    for o in os.map (rebase · p) do requireInit (← lookup (splitPlace o).1) o
  | _ => requireInit v p
  pure t

end MojoGrimoire.Check
