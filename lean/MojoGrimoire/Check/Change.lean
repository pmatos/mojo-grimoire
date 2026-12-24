import MojoGrimoire.Check.Loc
import MojoGrimoire.Check.LoadOrder
import MojoGrimoire.Check.PointerUse

/-!
The changes that the checker records, and the operands it checks again
once every operand of an operation is evaluated.

A call records as changed each place it is passed `mut`, once its
operands are checked; a call that returns a reference passed so changes
its origins. A `ref` parameter promises read-only access, so a place
passed to one is not changed. A change invalidates the references into
the elements of a list that the place holds: the `ref` bindings, and the
operands of an enclosing operation that were located before the call. A
literal operand is built only once every operand of its operation is evaluated,
so what its elements read is read late too (`literalLocs`). The changes
of a late getter wait for its operation, which checks them in its steps
(`MojoGrimoire.Check.settleSteps`).

Mojo reads a place operand only once every operand of its operation is
evaluated, and so it reads a call that returns a reference, used as a
value, and a reference argument is used during the call. Each such operand
is checked again then: the places it is read from must still be
initialized, and not invalidated by a change recorded after it was
checked.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- How many changes the state records so far: where an operand checked
now stands among them. -/
def mark : CheckM Nat := do pure (← get).changes.length

/-- The references bound with `ref` that a change of the place of shape `m`
as a whole invalidates: those into an element of a list that it holds. -/
def invalidatedBy (prog : Program) (m : Shape) : CheckM (List Name) := do
  let mut stale := []
  for v in (← get).vars do
    if let .alias _ ss _ _ := v.access then
      if ss.any (invalidates m) then stale := v.name :: stale
    if (← neededShapes prog v.ty).any (invalidates m) then stale := v.name :: stale
  pure stale

/-- Records that the place `p` is changed as a whole, and invalidates every
reference bound with `ref` into an element of a list that `p` holds. -/
def changePlace (prog : Program) (p : Place) : CheckM Unit := do
  for m in ← placeShapes prog p do
    let ns ← invalidatedBy prog m
    modify fun s => { s with stale := union s.stale ns, changes := s.changes.push m }

/-- The places among the arguments `args` that a call takes, once every
argument has been read: each `q^` passed to a `var` parameter, which Mojo
moves after the late getters of the arguments (#572). -/
def consumedArgs : List Param → List Expr → List Place
  | prm :: prms, a :: args =>
    (match prm.conv, a with
      | .owned, .transfer p | .deinit, .transfer p => [p]
      | _, _ => []) ++ consumedArgs prms args
  | _, _ => []

/-- The places among the arguments `args` that a call changes: those passed
`mut`. A call that returns a reference, passed `mut`, changes the places
it points into (`originPlaces`).
A `ref` parameter promises read-only access, so a place passed to one is
not changed. -/
def changedArgs (prog : Program) : List Param → List Expr → CheckM (List Place)
  | prm :: prms, a :: args => do
    let rest ← changedArgs prog prms args
    match prm.conv, a with
    | .mutable, .place q => pure (q :: rest)
    | .mutable, a => pure ((← originPlaces prog a) ++ rest)
    | _, _ => pure rest
  | _, _ => pure []

/-- A place passed `mut` is changed. -/
theorem changedArgs_cons_mutable_place (prog : Program) (name : Name) (ty : Ty)
    (prms : List Param) (q : Place) (args : List Expr) :
    changedArgs prog (⟨.mutable, name, ty⟩ :: prms) (.place q :: args) = (do
      let rest ← changedArgs prog prms args
      pure (q :: rest)) := by
  dsimp only [changedArgs]

/-- An argument passed by a convention other than `mut`, `ref` included,
changes no place. -/
theorem changedArgs_cons_other (prog : Program) (prm : Param) (prms : List Param)
    (a : Expr) (args : List Expr) (hm : prm.conv ≠ .mutable) :
    changedArgs prog (prm :: prms) (a :: args) =
      (changedArgs prog prms args >>= fun rest => pure rest) := by
  obtain ⟨c, n, t⟩ := prm
  cases c
  · dsimp only [changedArgs]
  · exact absurd rfl hm
  · dsimp only [changedArgs]
  · dsimp only [changedArgs]
  · dsimp only [changedArgs]
  · dsimp only [changedArgs]

/-- Whether a change of a place of one of the shapes `ms` invalidates a
reference into a place of one of the shapes `os` (`invalidates`). -/
def shapesInvalidated (ms os : List Shape) : Bool :=
  os.any fun o => ms.any (invalidates · o)

/-- Rejects the place `p`, located once `k` changes were recorded, when a
change recorded since then invalidates it. -/
def requireUnchanged (prog : Program) (p : Place) (k : Nat) : CheckM Unit := do
  let s ← get
  let later := s.changes.drop k
  unless later.isEmpty do
    if shapesInvalidated later (← placeShapes prog p) then
      flowThrow (CheckError.invalidatedReference p)

/-- The subscript `p[i]`, once its index `i` is evaluated: rejects `p`,
located once `k` changes were recorded, when the index invalidated it
(`requireUnchanged`). A subscript changes nothing: an array's
`__getitem__` takes `ref self`, which promises read-only access. -/
def subscript (prog : Program) (p : Place) (k : Nat) : CheckM Unit :=
  requireUnchanged prog p k

/-- The places that the operand `e` points into (`originPlaces`): a place
itself, and for a call that returns a reference, the places its origin
arguments point into, as written, so that a place below a reference keeps
the reference's own types (#1395); none for any other expression. -/
def locsOf (prog : Program) (e : Expr) : CheckM (List Place) :=
  originPlaces prog e

/-- Rejects a place among the operands' locations `ls` that a later operand
left uninitialized or invalidated: Mojo reads a place operand only once
every operand of its operation is evaluated, and a reference argument is
used during the call. Each operand gives the places it is read from, with
how many changes were recorded once it was checked. -/
def recheckLocs (prog : Program) (ls : List (List Place × Nat)) : CheckM Unit :=
  ls.forM fun (ps, k) => ps.forM fun p => do
    requireReadable prog p
    requireUnchanged prog p k

mutual
/-- The places that the `withDrops` in the place `p` destroy, in order. -/
def placeDrops : Place → List Place
  | .var _ => []
  | .field p _ => placeDrops p
  | .index p i => placeDrops p ++ exprDrops i
  | .deref _ e => exprDrops e
  | .transferred p => placeDrops p

/-- The places that the `withDrops` in the expression `e` destroy, in the
order in which elaboration destroys them: an operation's operands' first,
then those destroyed before it is performed, then after. -/
def exprDrops : Expr → List Place
  | .place p | .transfer p | .copy p => placeDrops p
  | .call _ args | .list _ args | .listInit _ args => exprsDrops args
  | .method p _ args => placeDrops p ++ exprsDrops args
  | .unary _ a => exprDrops a
  | .binary _ a b => exprDrops a ++ exprDrops b
  | .withDrops e pre early post => exprDrops e ++ pre ++ early ++ post
  | .temp _ e => exprDrops e
  | .callValue _ c args => exprDrops c ++ exprsDrops args
  | .int _ | .num _ | .bool _ | .str _ | .funRef _ => []

/-- The places that the `withDrops` in the expressions `es` destroy. -/
def exprsDrops : List Expr → List Place
  | [] => []
  | e :: es => exprDrops e ++ exprsDrops es
end

/-- Whether the place `p` is a part of one that a getter in the index `i`
destroys once it is called, so that reading `i` late does not read it. -/
def dropCovered (i : Expr) (p : Place) : Bool := (exprDrops i).any (overlaps · p)

/-- The parameters of the callee `f`, none when it has no signature. -/
def calleeParams (prog : Program) (f : Name) : List Param :=
  match callSig prog f with
  | .ok sig => sig.params
  | .error _ => []

/-- The places `ps` that the operand `e` is read from, with the elements of
the list that a view `e` gives shows, for all of which one stands (#1225), or
the content of the text that it shows (#1820), and with what a pointer that it
gives points to (`pointedLocs`). -/
def viewedLocs (prog : Program) (e : Expr) (ps : List Place) : CheckM (List Place) := do
  let ps := ps ++ (← pointedLocs prog e)
  let elem (p : Place) (m : Name) : CheckM (List Place) := do
    if (sliceOf m).any (!·.strided) && (← placeTy prog p) matches .list _ then
      pure (.index p (.int 0) :: ps)
    else pure ps
  match e with
  | .method p m _ | .withDrops (.method p m _) _ _ _ => elem p m
  | .call f (.place p :: _) | .withDrops (.call f (.place p :: _)) _ _ _ =>
    pure (if stringOp f matches some (.view _) then .index p (.int 0) :: ps else ps)
  | _ => pure ps

mutual
/-- The places that the operand `e` is read from once every operand of its
operation is evaluated: a place itself, or the origins of a call that
returns a reference, those of its origin arguments that are temporaries
left out. Mojo reads such a call's reference only then. A subscript that
Mojo reads late reads those of its getter's arguments then, when it calls
the getter (`lateGetter`, #191; `getterArgLocs`), and so does an element of an `Int`,
`n[i]`, those of its index (#1582), but the parts of what the getters in
its index destroy once they are called. A view that a slice of a list gives
is read from its elements (`viewedLocs`). -/
def lateLocs (prog : Program) : Expr → CheckM (List Place)
  | .place (.index q i) => do
    if ← intElemBool prog (.index q i) then
      pure (.index q i :: (← lateLocs prog i).filter (!dropCovered i ·))
    else pure [.index q i]
  | .place p => pure [p]
  | e@(.call f args) | e@(.withDrops (.call f args) _ _ _) =>
    if lateGetter prog f then do pure (← getterArgLocs prog f (calleeParams prog f) args).flatten
    else do viewedLocs prog e (← locsOf prog e)
  | e@(.withDrops (.place (.index q i)) _ _ _) => do
    if ← intElemBool prog (.index q i) then
      pure (.index q i :: (← lateLocs prog i).filter (!dropCovered i ·))
    else locsOf prog e
  | e => do viewedLocs prog e (← locsOf prog e)

/-- The places that the arguments `es` of the late getter `f`, for the
parameters `prms`, read when it is called, one list for each: none for an
argument built in its turn into a value of its own (`argTurn`), which no
operand after it reads; what the elements of a literal read once it is
built then (`elemLocsList`); and what any other argument reads late of
its own. -/
def getterArgLocs (prog : Program) (f : Name) :
    List Param → List Expr → CheckM (List (List Place))
  | _, [] => pure []
  | prms, e :: es => do
    let ps ← if argTurn prog f prms.head? e == .built then pure [] else match e with
      | .list _ es' | .withDrops (.list _ es') _ _ _ => elemLocsList prog es'
      | e => lateLocs prog e
    pure (ps :: (← getterArgLocs prog f prms.tail es))

/-- The places that `e`, an element of a literal or an argument, reads late
of its own (`lateLocs`). A literal reads only what a literal `[e]` of an
`Int`, the `Int` `e`, reads (#103); one that is an operand is read as
`literalLocs` says (#282) and one inside a literal as `elemLocs` says
(#308). -/
def nestedLocs (prog : Program) : Expr → CheckM (List Place)
  | .list .int [x] => lateLocs prog x
  | .list .. => pure []
  | e => lateLocs prog e

/-- The places that `e`, an element of a literal, reads once the literal
is built: a literal inside a literal, at any depth, is built in its turn,
so it reads what its own elements read so (`elemLocsList`), before the
enclosing literal's later elements move a place; any other element reads
what it reads late of its own (`nestedLocs`, #308). -/
def elemLocs (prog : Program) : Expr → CheckM (List Place)
  | .list _ es => elemLocsList prog es
  | e => nestedLocs prog e

/-- The places that the elements `es` of a literal read once it is built,
in order (`elemLocs`). -/
def elemLocsList (prog : Program) : List Expr → CheckM (List Place)
  | [] => pure []
  | e :: es => do pure ((← elemLocs prog e) ++ (← elemLocsList prog es))
end

/-- The places that the direct transfers among `es`, the operands of an
operation or the elements of a literal, move. The compiler moves them once
every operand is read, or once the literal is built, after its elements
are read, so a nested literal's places are not read in the state they
leave (#308). -/
def literalTransfers : List Expr → List Place
  | [] => []
  | .transfer q :: es | .temp _ (.transfer q) :: es => q :: literalTransfers es
  | _ :: es => literalTransfers es

mutual
/-- The places that the argument `e` of a call moves when it is a literal
of a known type, at any depth: the compiler builds it once every argument
is evaluated, so a later use finds them uninitialized (#758). -/
def builtMoves : Expr → List Place
  | .list .unknown _ => []
  | .list _ es => literalTransfers es ++ builtMovesList es
  | .withDrops e _ _ _ | .temp _ e => builtMoves e
  | _ => []

/-- The places that the literals among `es` move (`builtMoves`). -/
def builtMovesList : List Expr → List Place
  | [] => []
  | e :: es => builtMoves e ++ builtMovesList es
end

/-- The places among the arguments `args` that a call leaves uninitialized
once it is made: those that the literals among them move, then those it
takes (`consumedArgs`). -/
def takenArgs (ps : List Param) (args : List Expr) : List Place :=
  builtMovesList args ++ consumedArgs ps args

/-- The places that the literal `e` transfers when it is built: those
among its elements (`literalTransfers`), or none for another operand. -/
def operandTransfers : Expr → List Place
  | .list _ es | .withDrops (.list _ es) _ _ _ => literalTransfers es
  | _ => []

mutual
/-- The places that the transfers in `e` move, at any depth, those in the
indices of its places included. -/
def transfersIn : Expr → List Place
  | .transfer q => q :: placeTransfers q
  | .place q | .copy q => placeTransfers q
  | .method q _ args => placeTransfers q ++ transfersInList args
  | .call _ args | .list _ args | .listInit _ args => transfersInList args
  | .binary _ a b => transfersIn a ++ transfersIn b
  | .unary _ a | .withDrops a _ _ _ | .temp _ a => transfersIn a
  | .callValue _ c args => transfersIn c ++ transfersInList args
  | .int _ | .num _ | .bool _ | .str _ | .funRef _ => []

/-- The places that the transfers in `es` move (`transfersIn`). -/
def transfersInList : List Expr → List Place
  | [] => []
  | e :: es => transfersIn e ++ transfersInList es

/-- The places that the transfers in the place `p` move: `q` of a `q^`
it goes through, and those in its indices. -/
def placeTransfers : Place → List Place
  | .var _ => []
  | .field q _ => placeTransfers q
  | .transferred q => q :: placeTransfers q
  | .index q i => placeTransfers q ++ transfersIn i
  | .deref _ e => transfersIn e
end

/-- The places that the literal operand `e` reads once every operand of its
operation is evaluated: Mojo builds a literal operand only then (#282), so
what each element reads once it is built (`elemLocs`) is read then, a
literal nested in an element with them and not after its own later
siblings (#308), but nothing in what dies once it is built. An operand that
is no literal reads none so. -/
def literalLocs (prog : Program) : Expr → CheckM (List Place)
  | .list _ es => do pure (← es.mapM (elemLocs prog)).flatten
  | e@(.withDrops (.list _ es) _ _ _) => do
    pure ((← es.mapM (elemLocs prog)).flatten.filter (!dropCovered e ·))
  | _ => pure []

mutual
/-- The places that a literal inside `e` reads once it is built: the
places among its elements, and those of a literal inside one of them, in
turn; an element that is no literal reads no place here (#308). -/
def literalPlaceLocs : Expr → List Place
  | .list _ es | .withDrops (.list _ es) _ _ _ => literalPlaceLocsList es
  | _ => []

/-- The places that the literals among the elements `es` read once they
are built, in order (`literalPlaceLocs`). -/
def literalPlaceLocsList : List Expr → List Place
  | [] => []
  | .place p :: es => p :: literalPlaceLocsList es
  | e :: es => literalPlaceLocs e ++ literalPlaceLocsList es
end

/-- `ls`, the places of the elements `es` of a literal as checked, with
those each literal among them reads once it is built (`literalPlaceLocs`)
appended at that element's mark: the compiler builds a nested literal in
its turn, before the enclosing literal's later elements are read (#308). -/
def literalElemLocs :
    List Expr → List (List Place × Nat) → List (List Place × Nat)
  | e :: es, (ps, k) :: ls =>
    (ps ++ (match e with | .list .. => literalPlaceLocs e | _ => []), k) :: literalElemLocs es ls
  | _, ls => ls

/-- `ls`, the places of the elements `es` of a literal that initializes a
value where it stands, as checked: a literal among them, an `Int` of one
element included, is built in its turn (`standing`, #1397), so what it
reads is read then, and not once the enclosing literal is built. An
element that is a place is read in its turn too, an element of an `Int`
with its index, so only the place itself is read once it is built (#1582). -/
def standingLocs :
    List Expr → List (List Place × Nat) → List (List Place × Nat)
  | e :: es, (ps, k) :: ls =>
    (match e with
      | .list .. | .withDrops (.list ..) .. => []
      | .place p => [p]
      | _ => ps, k) :: standingLocs es ls
  | _, ls => ls

/-- Rechecks the places `ls` of the elements `es` of a literal once it is
built, where it stands or not (`standing`). -/
def recheckBuilt (prog : Program) (es : List Expr) (ls : List (List Place × Nat)) : CheckM Unit := do
  recheckLocs prog ((if (← get).standing then standingLocs else literalElemLocs) es ls)

/-- Rechecks the operands among `es`, read from their `lateLocs`, with
`recheckLocs`. `ks` holds, for each operand, how many changes were recorded
once it was checked. -/
def recheckPlaces (prog : Program) (es : List Expr) (ks : List Nat) : CheckM Unit := do
  recheckLocs prog (← (es.zip ks).mapM fun (e, k) => do pure (← lateLocs prog e, k))

/-- Rechecks the literal operands among `es`, read from their `literalLocs`,
as `recheckLocs` does; `ks` as for `recheckPlaces`. A place that a later
operand transfers, `q^`, may be uninitialized now: the compiler builds the
literal before it takes `q`, so `print([b[0]], b^)` runs, but not before a
call that takes `q^` runs, so `print([b[0]], take(b^))` is rejected. A
transfer that the explicit form moves into a hidden cell, as an origin
argument of a call that returns a reference, is such an operand too
(#38). So is a transfer among the literal operand's own elements, which
the compiler moves once it is built, so `print(r > [[b[0]], b^])` runs
(#308), unless a later operand transfers that place too: a call that
takes it runs first, so `f([[b[0]], b^], take(b^))` is rejected. -/
def recheckLiterals (prog : Program) : List Expr → List Nat → CheckM Unit
  | e :: es, k :: ks => do
    for p in ← literalLocs prog e do
      tryCatch (do let _ ← readPlace prog p) fun err => do
        -- Only a failed read needs the transfers. Scanning every suffix
        -- on success would make a flat iterable literal quadratic (#759).
        let taken := transfersInList es
        let moved := literalTransfers es
          ++ (operandTransfers e).filter fun q => !taken.any (overlaps · q)
        unless err matches .uninitializedUse _ && moved.any (overlaps · p) do throw err
      requireUnchanged prog p k
    recheckLiterals prog es ks
  | _, _ => pure ()

/-- Rechecks the arguments `args` of a call once every one is evaluated:
what checking them gave, `ls` (`recheckLocs`), then what a literal among
them reads (`recheckLiterals`). -/
def recheckArgs (prog : Program) (args : List Expr) (ls : List (List Place × Nat)) : CheckM Unit := do
  recheckLocs prog ls
  recheckLiterals prog args (ls.map (·.2))

end MojoGrimoire.Check
