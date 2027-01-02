import MojoGrimoire.Check.WrittenOrigins
import MojoGrimoire.Check.State
import MojoGrimoire.Check.PointerMethods

/-!
When a pointer may be used (#1822).

A pointer is a reference kept in a value. The type of what holds it names the
places that it may point to, and each use of the pointer needs all of them:
none may have been invalidated, as an element of a list is when the list
changes, and none moved away. A use of the pointer alone, such as a copy,
finds a part of what it names destroyed; one that may reach the target finds
it uninitialized.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The shape of the place that the part `p` of an origin names. -/
def _root_.MojoGrimoire.Core.OriginPart.shape (p : OriginPart) : Shape :=
  (p.root, p.steps.flatMap fun
    -- The bytes of the texts in a list are elements that none of its own is (`bytesStep`).
    | .field f => if f == bytesMethod then [.field f, .listElem] else [.field f]
    | .element | .index | .indexBy _ => [.listElem]
    | .pointee | .origin | .mut _ => [])

/-- The shapes of the places that the pointers in a value of type `t` may
point to. -/
def originShapes (t : Ty) : List Shape := (originParts t).map (·.shape)

/-- The targets of the pointers in a value of type `t` whose origin a caller
gives (`MojoGrimoire.Core.openRoot`), each a variable that holds a value and
that no name reaches. A struct with origin parameters has the targets of its
fields. -/
def openTargets (prog : Program) : Nat → Ty → List VarState
  | 0, _ => []
  | n + 1, .listIter t (.pointer k (.parts ps)) | n + 1, .listIter t (.held k (.parts ps)) =>
    let access : Access := match k with
      | .changing => .mutable
      | .reading => .readOnly
      | _ => .refParam
    ((ps.filter fun p => isOpenRoot p.root).map fun p => ⟨p.root, t, access, [], [], [[]], [], []⟩) ++ openTargets prog n t
  | n + 1, .list t | n + 1, .array t _ | n + 1, .listIter t _ => openTargets prog n t
  | n + 1, .struct s =>
    if (heldParts s).2.isEmpty then [] else
    let below := ((findStruct prog s).elim [] (·.fields)).flatMap fun (f, _) =>
      ((fieldOf prog (.struct s) f).toOption.map (openTargets prog n)).getD []
    below.foldl (fun vs v => if vs.any (·.name == v.name) then vs else vs ++ [v]) []
  | _, _ => []

/-- The targets of the pointers that the parameters of `fd` take, as its body
finds them (`openTargets`). -/
def openStates (prog : Program) (fd : FunDecl) : List VarState :=
  (fd.params.flatMap fun p => openTargets prog (prog.structs.length + 8) p.ty).foldl
    (fun vs v => if vs.any (·.name == v.name) then vs else vs ++ [v]) []

/-- Rejects a use of the place `p` of the variable `v` when a change
invalidated a pointer in it. -/
def requireFresh (v : VarState) (p : Place) : CheckM Unit := do
  if (← get).stale.contains v.name then flowThrow (.invalidatedReference p)

/-- Whether `t` is the type of an iterator that a variable holds (#1825). -/
def walksValues : Ty → Bool
  | .struct s => s.startsWith "_" && iteratorGenerics.any fun (g, _) => s.startsWith (g ++ "[")
  | _ => false

/-- Whether `t` is the type of a t-string, or of a value that holds one (#1820). -/
def showsHoles : Ty → Bool
  | .struct s => (s.splitOn (valueTemplate ++ "[")).length > 1
  | .list t | .array t _ => showsHoles t
  | _ => false

/-- Rejects a use of a pointer of type `t` when a place that it may point to
holds no value: as an uninitialized value when the use `reaches` the target,
as every use of an iterator or a t-string does, or the target was an element of a list or
memory that was given away (`givenAway`), and otherwise as one partly destroyed. -/
def requireTargets (t : Ty) (reaches : Bool) : CheckM Unit := do
  let reaches := reaches || walksValues t || showsHoles t
  for q in originParts t do
    if q.root == consumedRoot then flowThrow (.uninitializedUse q.place)
    if let some w := (← get).vars.find? (·.name == q.root) then
      let path := (splitPlace q.place).2
      unless initialized w.uninit path && !(w.moved ++ w.pieces).any (path.isPrefixOf ·) do
        if reaches || q.steps.contains .element || givenAway w.ty then flowThrow (.uninitializedUse q.place)
        else flowThrowAt .ends (.partiallyDestroyed q.root)

/-- The type of the value of `e` when the program writes it there, with the places that it names: that before the
value, as in `V[origin_of(a)](raw=1)`, or that in the name of the method of a struct, `V[origin_of(a)].make(1)`. -/
def writtenTy? (prog : Program) : Expr → Option Ty
  | .list t _ | .withDrops (.list t _) .. => some t
  | .call f _ | .withDrops (.call f _) .. => if !f.contains '$' then none else
    match callSig prog f with
    | .ok sig => if (originParts sig.result).any (callerRoot? ·.root |>.isSome) then some (substOrigins [] [] sig.result) else none
    | .error _ => none
  | _ => none

/-- Whether the end of a value of the type `t` is a use of the places that `t` names, as that of each struct is whose
value no register holds. -/
def endUses (prog : Program) (t : Ty) : Bool :=
  match t with
  | .struct s => holdsPointer t && !(findStruct prog s).any (·.registerPassable)
  | _ => false

/-- Rejects the value of `e`, of the type `t`, as an operand of a call when its type is written there, as in
`V[origin_of(a)](raw=1)`, and names a place that holds no value: to give it to a call is a use of `a`. -/
def requireWritten (e : Expr) (t : Ty) : CheckM Unit := do
  match e with
  | .list .. | .withDrops (.list ..) .. | .temp _ (.list ..) | .temp _ (.withDrops (.list ..) ..) => requireTargets t true
  | _ => pure ()

/-- Rejects the value of `e` when its type, written there, names a place that holds no value and its end is a use of
that place (`endUses`). -/
def requireOwners (prog : Program) (e : Expr) : CheckM Unit := do
  if let some t := writtenTy? prog e then if endUses prog t then requireTargets t false

/-- Rejects a use of a pointer of type `t` when a part of a place that it may
point to was moved away, whatever part the use reaches. -/
def requireWhole (t : Ty) : CheckM Unit := do
  for q in originParts t do
    if let some w := (← get).vars.find? (·.name == q.root) then
      let path := (splitPlace q.place).2
      if !w.uninit.any (·.isPrefixOf path) && w.uninit.any (fun u => path.isPrefixOf u && u != path) then
        flowThrowAt .ends (.partiallyDestroyed q.root)

/-- The error of an index in the origins of the type `t` (`subscriptError`). -/
def originIndexError (prog : Program) (scope : IndexScope) (t : Ty) : Option CheckError :=
  (originParts t).findSome? fun p => subscriptError prog scope ((scope p.root).map (·.1)) p.steps

/-- The error of an origin in a type of the signature of `fd` that names no
parameter: a name that is none and no origin parameter. Or that of one that the function may not
change, given for a parameter `[o: MutOrigin]` (`narrowedError?`). -/
def signatureOriginError (prog : Program) (fd : FunDecl) : Option CheckError :=
  (fd.params.map (·.ty) ++ [fd.result]).findSome? fun t =>
    narrowedError? prog (fd.params.map (·.name)) t <|>
    ((pointedParts t).findSome? fun (k, p) => match originName? p.root with
      | some x => if k == .inferred then some (noOriginError prog false x) else none
      | none => if fd.params.any (·.name == p.root) then none else some (noOriginError prog true p.root)) <|>
    originIndexError prog (paramScope fd) t

/-- Rejects an origin in the type `t` that names nothing in scope, a
variable where an origin is expected, or one that the function may not change where a
struct needs one that it may (`narrowedError?`). -/
def rejectOriginNames (prog : Program) (t : Ty) : CheckM Unit := do
  let vars := (← get).vars
  let known (x : Name) := vars.any (·.name == x)
  for q in originParts t do
    if let some x := originName? q.root then
      -- The origin that a parameter `x: Pointer[T, _]` leaves open.
      if vars.any fun v => v.name == x && (originParts v.ty).any (·.root == q.root) then continue
      -- An origin parameter of the struct that the method is in.
      if x.startsWith "Self." then continue
      if known x then throw (.valueAsType x)
      -- A type with an origin parameter that leads to no place, as in a view that holds a number, gives no target.
      unless known q.root || vars.any (fun v => (originParts v.ty).any (·.root == q.root)) do throw (noOriginError prog false x)
    else unless known q.root || q.root == consumedRoot do throw (noOriginError prog true q.root)
  if let some e := originIndexError prog (fun x => (vars.find? (·.name == x)).map fun v => (v.ty, v.access matches .owned | .mutable)) t then throw e
  (narrowedError? prog (vars.map (·.name)) t).forM throw

/-- Rejects a use of the pointers in the place `p` of the variable `v`: one
that was invalidated, or whose target is gone (`requireTargets`). -/
def requirePointers (v : VarState) (p : Place) (reaches : Bool := false) : CheckM Unit := do
  if holdsPointer v.ty then
    requireFresh v p
    requireTargets v.ty reaches

/-- Whether the receiver `p`, of type `t`, of the method `m` is read again
once the arguments are evaluated: a pointer whose target the call names is
not. -/
def readAgain (reads : Bool) (t : Ty) (m : Name) : Bool := reads && !(isPointer t && pointeeMethod m)

end MojoGrimoire.Check
