import MojoGrimoire.Check.ConstantOperand
import MojoGrimoire.Check.Change
import MojoGrimoire.Check.Generics
import MojoGrimoire.Check.Operators
import MojoGrimoire.Check.PointerValid
import MojoGrimoire.Check.PreludeNames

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

/-- Whether `t` is a type that the library declares, or one of its iterators. -/
def isLibraryTy (t : Ty) : Bool := walksValues t || match t with | .struct s => isAppliedName s | _ => false

/-- Whether the variables `vars` are those of a method of a type of the library: its own body
asks for nothing that its declaration does not promise. -/
def inLibraryMethod (vars : List VarState) : Bool := vars.any fun v =>
  v.name == "self" && isLibraryTy v.ty

/-- Whether the place `p` is a field of a value of a type of the library, which only the library's
own functions name. -/
def inLibraryValue (prog : Program) (p : Place) : CheckM Bool := do
  let .field q _ := p | return false
  pure (isLibraryTy (← tryCatch (placeTy prog q) fun _ => pure .unknown))

/-- Gives the type `t` of a value that `.copy()` copies explicitly, when it
can be copied: a list or an array whose element type cannot be copied is
`violatedConstraint`, and a struct that cannot be copied has no `.copy()`,
`uncopyable`. -/
def requireCopyable (prog : Program) (t : Ty) : CheckM Ty := do
  if lacksEvidence prog t "copy" 0 && !inLibraryMethod (← get).vars then throw (.unprovenConstraint "copy") else
  if copyingOf prog t == .none then
    throw (if unprovenMethod prog t "copy" then .unprovenConstraint "copy"
      else if t matches .list _ | .array .. then .violatedConstraint t "copy" else uncopyable t)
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

/-- The name in a place that stands for what a `ref` of the program refers to, where it is
transferred by the name of the `ref`. Its digit keeps the views' names from replacing it
(`MojoGrimoire.Parse.viewName`). -/
def unownedPlace : Name := "$ref0unowned"

/-- Whether the value in the place `p` has no origin of its own, so that
`p^` cannot transfer it out: `p` goes through an element of a list or an
array, which would be left with a hole, or is reached through a reference
bound with `ref`, mutable or not (`unownedPlace`). -/
def noOwnOrigin (p : Place) : CheckM Bool := do
  if p matches .deref "$ref0unowned" _ then return true
  pure (splitPlace.indexed p || (← lookup (splitPlace p).1).access matches .alias ..)

/-- The error of a transfer out of the place `p`, which has no origin of its
own (`noOwnOrigin`): a constant is known at compile time (#2056). -/
def originless (p : Place) : CheckError :=
  if constantPlace p then .transferFromConstant p else .transferFromElement p

/-- Whether the call `e` gives a value, no reference: its signature is known
and has no origin, or it calls a function value. -/
def givesValue (prog : Program) : Expr → CheckM Bool
  | .call f _ => pure (callSig prog f matches .ok ⟨_, _, _, none, _⟩)
  | .method p m args => do
    pure (methodSig prog (← placeTy prog p) m args.length matches .ok ⟨_, _, _, none, _⟩)
  | .callValue (.fn ..) _ _ => pure true
  | .withDrops e _ _ _ | .temp _ e => givesValue prog e
  | _ => pure false

/-- Whether `p` is a field, at any depth, of a value that a call gives, but no
element of a tuple. Such a value is held in a temporary that dies whole
(#1599): `p^` where a value is borrowed only borrows the field, and where one
is taken it would leave the temporary in part (`requireTransferable`). The
look leaves the state as it was: the use of `p` types it again. -/
def fieldOfValue (prog : Program) : Place → CheckM Bool
  | .field p _ => do
    let s ← get
    let t ← placeTy prog p
    set s
    if isTupleTy t then return false
    match p with
    | .deref _ e => givesValue prog e
    | p => fieldOfValue prog p
  | _ => pure false

/-- Whether `p` is a field, at any depth, of a subscript that a getter reads and a setter writes.
The subscript is no value and no place in memory, so nothing moves out of a part of it (#1594). -/
def fieldOfSubscript (prog : Program) : Place → CheckM Bool
  | .field (.deref _ (.method q "__getitem__" _)) _
  | .field (.deref _ (.temp _ (.method q "__getitem__" _))) _ => do
    let s ← get
    let t ← placeTy prog q
    set s
    pure (hasMethod prog t "__setitem__")
  | .field (.deref _ (.call f (.place q :: _))) _ => do
    unless f.endsWith ".__getitem__" do return false
    let s ← get
    let t ← placeTy prog q
    set s
    pure (hasMethod prog t "__setitem__")
  | .field p _ => fieldOfSubscript prog p
  | _ => pure false

/-- Whether `p` is `e[]`, what an optional value that the call `e` gives holds: it can only be
borrowed. -/
def heldByValue (prog : Program) : Place → CheckM Bool
  | .deref _ (.method (.deref x e) "__getitem__" []) | .deref _ (.temp _ (.method (.deref x e) "__getitem__" [])) => do
    if !(← givesValue prog e) then return false
    let s ← get
    let t ← placeTy prog (.deref x e)
    set s
    pure (isOptionalTy t)
  | _ => pure false

/-- Rejects a transfer out of the place `p` when it has no origin of its own (`noOwnOrigin`). -/
def rejectOriginless (prog : Program) (p : Place) : CheckM Unit := do
  if ← noOwnOrigin p then throw (if ← heldByValue prog p then .transferFromBorrowed p else originless p)

/-- The error of `p^` once typing `p` fails with `e`. A subscript of a
struct that declares `__getitem__` is a call of its getter, whose value
has no origin of its own (`transferFromElement`, #1594); without a getter
the struct is no list (`notAList`). The name of a type is no variable, but
stands for what is known at compile time (`transferFromConstant`, #1814), and
that of a function is a value with no origin, as a method is. -/
def subscriptTransfer (prog : Program) (p : Place) : CheckError → CheckError
  | .notAList (.struct s) =>
    if p matches .index .. && hasMethod prog (.struct s) "__getitem__" then .transferFromElement p
    else .notAList (.struct s)
  | .unknownVariable x =>
    if p != .var x then .unknownVariable x
    else if namesType prog x then .transferFromConstant p
    else if (findFun prog x).isSome then .transferFromElement p else .unknownVariable x
  | .immutablePlace q =>
    if q != p then .immutablePlace q else match p with
    | .field (.var x) m =>
      if (typeKind? prog x m).any (·.isMethod) then .transferFromElement p else .transferFromConstant p
    | _ => .immutablePlace q
  | e => if namesMethod e then .transferFromElement p else e
where
  /-- Whether `e` is the error of `p` when it names a method without a call. -/
  namesMethod (e : CheckError) : Bool :=
    match p, e with
    | .field _ f, .unsupportedBoundMethod m | .field _ f, .ambiguousCall m => f == m
    | .field _ f, .ambiguousStringLength => f == "__len__"
    | _, _ => false

/-- Rejects `p^` inside a place whose own value is not moved, when the value
in `p` is not used by value and no transfer could take it: it has no origin
of its own, or the function may not change its variable. A constant is in no
place (`constantPlace`). -/
def requireMovable (prog : Program) (p : Place) : CheckM Unit := do
  if constantPlace p then throw (CheckError.transferFromConstant p)
  if ← fieldOfSubscript prog p then throw (CheckError.transferFromElement p)
  if ← fieldOfValue prog p then return
  unless byValueIn prog (← placeTy prog p) do
    if ← noOwnOrigin p then throw (CheckError.transferFromElement p)
    unless (← lookup (splitPlace p).1).access.canEnd do
      throw (CheckError.transferFromBorrowed p)

/-- Rejects unless the value in the place `p` may be transferred out, and
gives its type. It must have an origin of its own (`noOwnOrigin`), checked
before anything else, be initialized, and the function must own it, or
hold it `mut`: a `read` or `ref` parameter cannot give its value away. -/
def requireTransferable (prog : Program) (p : Place) : CheckM Ty := do
  let t ← placeTy prog p
  if ← fieldOfSubscript prog p then throw (CheckError.transferFromElement p)
  if ← fieldOfValue prog p then
    flowThrowAt .ends (.partiallyDestroyed (splitPlace p).1)
    return t
  rejectOriginless prog p
  let t ← readPlace prog p
  unless (← lookup (splitPlace p).1).access.canEnd do
    throw (CheckError.transferFromBorrowed p)
  pure t

/-- Rejects `p^` as the value of a new place, `notMovable`, when its type lacks
`Movable` (`lacksBound`, #1333, #2051). A call takes such a value where it
stands, as its argument or its receiver. -/
def requireStorable (prog : Program) (p : Place) : CheckM Unit := do
  let t ← placeTy prog p
  if lacksBound prog t "Movable" then throw (CheckError.notMovable t)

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

/-- The type that `load` gives for a literal of the elements `es` once it is
built. One built where it stands (`standing`) then leaves the places that
its elements transfer uninitialized (#758). -/
def loadStanding (prog : Program) (es : List Expr) (load : CheckM Ty) : CheckM Ty := do
  let t ← load
  if (← get).standing then
    for q in literalTransfers es do markMoved prog q
  pure t

/-- A transfer requires a live value and marks its storage as moved. -/
def transferPlace (prog : Program) (p : Place) : CheckM Ty := do
  let t ← requireTransferable prog p
  markMoved prog p
  pure t

/-- Rejects `p^` when the value in `p` has no origin of its own
(`noOwnOrigin`), as the compiler does once it has typed `p`, by `typed`
(#85, #119): before it looks at what is initialized or invalidated, at a
constant index, or at the parameter `p^` is passed to, or a struct's getter
(`subscriptTransfer`). The look leaves the state as it was: `checkIndices`
types `p` again, and with it the temporaries that `p` makes. -/
def requireOwnOrigin (prog : Program) (p : Place) (typed : CheckM Unit) : CheckM Unit := do
  let s ← get
  tryCatch typed (throw <| subscriptTransfer prog p ·)
  unless ← fieldOfValue prog p do
    rejectOriginless prog p
  set s

end MojoGrimoire.Check
