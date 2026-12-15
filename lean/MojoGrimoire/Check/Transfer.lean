import MojoGrimoire.Check.Change

/-!
Reading a place as a value, and transferring the value out of it, Mojo's
`p^`. A read copies the value implicitly, unless the place's location is
used, as a comparison of arrays or lists uses its operands (#166, #185).
An explicit copy, `p.copy()`, needs a type that can be copied.
A transfer needs a value with an origin of its own, initialized, in a
variable that the function owns or holds `mut`, and leaves the place
uninitialized.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- Rejects an implicit copy of a value of the type `t`, unless it is
implicitly copyable, while copies are checked (`copyChecks`). The compiler
asks there whether the value can be copied trivially, so a rejected cycle
of fields that the search for trivial copies finds from it (`copyCycle`)
is the error of the body that copies it, located at the struct on the
cycle (#1417). -/
def requireImplicitCopy (prog : Program) (t : Ty) : CheckM Unit := do
  unless (← get).copyChecks do return
  if copyingOf prog t != .implicit then throw (CheckError.implicitCopy t)
  if let some v := copyCycle prog t then throw (CheckError.recursiveStruct v)

/-- Gives the type `t` of a value that `.copy()` copies explicitly, when it
can be copied: a list or an array whose element type cannot be copied is
`violatedConstraint`, and a struct that cannot be copied has no `.copy()`,
`notCopyable`. -/
def requireCopyable (prog : Program) (t : Ty) : CheckM Ty :=
  if copyingOf prog t == .none then
    (if t matches .list _ | .array .. then throw (CheckError.violatedConstraint t "copy")
     else throw (CheckError.notCopyable t))
  else pure t

/-- Runs `check`; when it reports an implicit copy, or a rejected cycle
that a copy finds, checks the same again
without the checks of implicit copies (`copyChecks`), and reports any other
error of that before the copy: the compiler reports a copy only once the
types fit, in a call (#89), a declaration, an assignment and a `return`
(#96 parts 9 and 11). -/
def copyLast {α : Type} (check : CheckM α) : CheckM α :=
  tryCatch check fun err => do
    unless err matches .implicitCopy _ | .recursiveStruct _ do throw err
    modify ({ · with copyChecks := false })
    discard check
    throw err

/-- Runs `check` under `copyLast` when `base` is a list: a list literal
index of a `List` fits no overload of `__getitem__`, and the compiler
reports that misfit before the literal's elements' copies. An index of an
array, or of another type, keeps its elements' copies first, since the
compiler converts the literal to the element type there (#386). -/
def copyLastIfList {α : Type} (base : Option Ty) (check : CheckM α) : CheckM α :=
  match base with
  | some (.list _) => copyLast check
  | _ => check

/-- The check of an index of a list puts its misfit before its elements'
implicit copies. -/
theorem copyLastIfList_list {α : Type} (u : Ty) (check : CheckM α) :
    copyLastIfList (some (.list u)) check = copyLast check := rfl

/-- The check of an index that is no list keeps its elements' implicit
copies first. -/
theorem copyLastIfList_other {α : Type} {base : Option Ty}
    (h : ∀ u, base ≠ some (.list u)) (check : CheckM α) :
    copyLastIfList base check = check := by
  match base with
  | none => rfl
  | some (.list u) => exact absurd rfl (h u)
  | some .int => rfl
  | some .bool => rfl
  | some .str => rfl
  | some .noneType => rfl
  | some (.struct _) => rfl
  | some (.array _ _) => rfl
  | some .unknown => rfl
  | some (.fn ..) => rfl

/-- Reads the place `p` as a value, which copies it implicitly
(`requireImplicitCopy`). -/
def copyPlace (prog : Program) (p : Place) : CheckM Ty := do
  let t ← readPlace prog p
  requireImplicitCopy prog t
  pure t

/-- Reads the place `p` by reference, uncopied, when `asRef` holds, and
copies it otherwise (`copyPlace`). -/
def usePlace (prog : Program) (asRef : Bool) (p : Place) : CheckM Ty :=
  if asRef then readPlace prog p else copyPlace prog p

/-- Whether the value in the place `p` has no origin of its own, so that
`p^` cannot transfer it out: `p` goes through an element of a list or an
array, which would be left with a hole, or is reached through a reference
bound with `ref`, mutable or not. -/
def noOwnOrigin (p : Place) : CheckM Bool := do
  pure (splitPlace.indexed p || (← lookup (splitPlace p).1).access matches .alias ..)

/-- Rejects unless the value in the place `p` may be transferred out, and
gives its type. It must have an origin of its own (`noOwnOrigin`), checked
before anything else, be initialized, and the function must own it, or
hold it `mut`: a `read` or `ref` parameter cannot give its value away. -/
def requireTransferable (prog : Program) (p : Place) : CheckM Ty := do
  let _ ← placeTy prog p
  if ← noOwnOrigin p then throw (CheckError.transferFromElement p)
  let t ← readPlace prog p
  unless (← lookup (splitPlace p).1).access.canChange do
    throw (CheckError.transferFromBorrowed p)
  pure t

/-- A move from a whole owner touches the moved field as well as that
owner. Record the field now, before joining branches: another branch may
have moved the enclosing part whole. An intervening whole move cuts off
an earlier touch, so a field added since then can leave no trace once
moved out again (#145). A move of the root clears the whole history. -/
def touchedAfterMove (v : VarState) (path : Path) : List Path :=
  if path.isEmpty then [] else
    let owners := above path v.held
    let kept := union (v.touched.filter fun c => c == path || !path.isPrefixOf c) owners
    let inherited := (above path v.touched).any fun c =>
      !v.moved.any fun m => c.isPrefixOf m && m.isPrefixOf path
    if !owners.isEmpty || inherited then union kept [path] else kept

/-- Records that the value was taken out of the place `p`, leaving it
uninitialized and holding nothing, with no pieces. It is recorded as moved,
and a part held whole above it as touched. In Mojo, `p^` of an `Int` or a
`Bool` is the place `p`, which inference puts in its stead. -/
def markMoved (prog : Program) (p : Place) : CheckM Unit := do
  let (x, path) := splitPlace p
  let v ← lookup x
  setVar { v with uninit := uninitialize v.uninit path, moved := path :: v.moved,
                  held := initPart prog v.held v.ty path,
                  touched := touchedAfterMove v path,
                  pieces := v.pieces.filter (!path.isPrefixOf ·) }

/-- A transfer requires a live value and marks its storage as moved. -/
def transferPlace (prog : Program) (p : Place) : CheckM Ty := do
  let t ← requireTransferable prog p
  markMoved prog p
  pure t

end MojoGrimoire.Check
