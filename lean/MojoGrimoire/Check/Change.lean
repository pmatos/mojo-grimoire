import MojoGrimoire.Check.Loc

/-!
The changes that the checker records, and the operands it checks again
once every operand of an operation is evaluated.

A call records as changed each place it is passed `mut`, or `ref` when
the compiler may take it as passed mutably, once its operands are checked;
a call that returns a reference passed so changes its origins. A place the
compiler may take as passed mutably is one that may be changed, a `ref`
parameter, whose mutability the compiler does not know, a `ref` binding to
one, or a place reached through them, and it is not reached through `q^`
(`MojoGrimoire.Check.subscriptsMutable`, #314). That invalidates the
references into the elements of a list that the place holds: the `ref`
bindings, and the operands of an enclosing operation that were located
before the call.

A subscript `q[i]` of an array `q` that may change changes `q` too, for
the references into an element of a list inside it (#282): the compiler
calls `__getitem__` with a mutable `self`, which invalidates them. A
`read` parameter, or `q` reached through `p^`, passes an immutable one;
a `ref` parameter passes one that may be mutable. Such a reference bound
with `ref` is invalidated apart (`State.interior`): a store through it is
rejected only when it was invalidated before the store's value. A literal
operand is built only once every operand of its operation is evaluated,
so what its elements read is read late too (`literalLocs`).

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
    if let .alias os _ _ _ := v.access then
      for o in os do
        if (splitPlace o).1 == m.1 then
          if invalidates m (← shapeOf prog o) then stale := v.name :: stale
  pure stale

/-- Records that the place `p` is changed as a whole, and invalidates every
reference bound with `ref` into an element of a list that `p` holds: in
the state's `stale`, or, `apart`, in its `interior`. -/
def recordChange (prog : Program) (p : Place) (apart : Bool) : CheckM Unit := do
  for q in resolvePlace (← get).vars p do
    let m ← shapeOf prog q
    let ns ← invalidatedBy prog m
    modify fun s => if apart then { s with interior := union s.interior ns, changes := s.changes ++ [m] }
      else { s with stale := union s.stale ns, changes := s.changes ++ [m] }

/-- Records that the place `p` is changed as a whole (`recordChange`). -/
def changePlace (prog : Program) (p : Place) : CheckM Unit := recordChange prog p false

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
`mut`, and those passed `ref` that the compiler may take as passed mutably
(`subscriptsMutable`, #314). A call that returns a reference changes its
origins. -/
def changedArgs (prog : Program) : List Param → List Expr → CheckM (List Place)
  | prm :: prms, a :: args => do
    let rest ← changedArgs prog prms args
    match prm.conv, a with
    | .mutable, .place q => pure (q :: rest)
    | .ref, .place q => if ← subscriptsMutable q then pure (q :: rest) else pure rest
    | .mutable, a | .ref, a =>
      match ← possibleLocation prog a with
      | some (os, m) => pure (if prm.conv == .mutable || m then os ++ rest else rest)
      | none => pure rest
    | _, _ => pure rest
  | _, _ => pure []

/-- A place passed `mut` is changed. -/
theorem changedArgs_cons_mutable_place (prog : Program) (name : Name) (ty : Ty)
    (prms : List Param) (q : Place) (args : List Expr) :
    changedArgs prog (⟨.mutable, name, ty⟩ :: prms) (.place q :: args) = (do
      let rest ← changedArgs prog prms args
      pure (q :: rest)) := by
  dsimp only [changedArgs]

/-- A place passed `ref` is changed when the compiler may take it as passed
mutably. -/
theorem changedArgs_cons_ref_place (prog : Program) (name : Name) (ty : Ty)
    (prms : List Param) (q : Place) (args : List Expr) :
    changedArgs prog (⟨.ref, name, ty⟩ :: prms) (.place q :: args) = (do
      let rest ← changedArgs prog prms args
      if ← subscriptsMutable q then pure (q :: rest) else pure rest) := by
  dsimp only [changedArgs]

/-- An argument passed by a convention other than `mut` or `ref` changes no
place. -/
theorem changedArgs_cons_other (prog : Program) (prm : Param) (prms : List Param)
    (a : Expr) (args : List Expr) (hm : prm.conv ≠ .mutable) (hr : prm.conv ≠ .ref) :
    changedArgs prog (prm :: prms) (a :: args) =
      (changedArgs prog prms args >>= fun rest => pure rest) := by
  obtain ⟨c, n, t⟩ := prm
  cases c
  · dsimp only [changedArgs]
  · exact absurd rfl hm
  · dsimp only [changedArgs]
  · exact absurd rfl hr
  · dsimp only [changedArgs]
  · dsimp only [changedArgs]

/-- Rejects the place `p`, located once `k` changes were recorded, when a
change recorded since then invalidates it. -/
def requireUnchanged (prog : Program) (p : Place) (k : Nat) : CheckM Unit := do
  let s ← get
  let later := s.changes.drop k
  unless later.isEmpty do
    for q in resolvePlace s.vars p do
      let o ← shapeOf prog q
      if later.any (invalidates · o) then flowThrow (CheckError.invalidatedReference p)

/-- The subscript `p[i]`, once its index `i` is evaluated: rejects `p`,
located once `k` changes were recorded, when the index invalidated it
(`requireUnchanged`). When `p` is an array that `subscriptsMutable`,
records that `p` is changed as a whole, and invalidates the references
bound with `ref` into an element of a list that `p` holds, apart (#282). -/
def subscript (prog : Program) (p : Place) (k : Nat) : CheckM Unit := do
  requireUnchanged prog p k
  unless ← subscriptsMutable p do return
  if (← placeTy prog p) matches .array .. then recordChange prog p true

/-- The origins of the call `e` that returns a reference, those of its
origin arguments that are temporaries left out; none for any other
expression. -/
def locsOf (prog : Program) (e : Expr) : CheckM (List Place) := do
  pure (((← locOf prog e).map (·.1)).getD [])

/-- Rejects a place among the operands' locations `ls` that a later operand
left uninitialized or invalidated: Mojo reads a place operand only once
every operand of its operation is evaluated, and a reference argument is
used during the call. Each operand gives the places it is read from, with
how many changes were recorded once it was checked. -/
def recheckLocs (prog : Program) (ls : List (List Place × Nat)) : CheckM Unit :=
  ls.forM fun (ps, k) => ps.forM fun p => do
    let _ ← readPlace prog p
    requireUnchanged prog p k

mutual
/-- The places that the operand `e` is read from once every operand of its
operation is evaluated: a place itself, or the origins of a call that
returns a reference, those of its origin arguments that are temporaries
left out. Mojo reads such a call's reference only then. A subscript that
Mojo reads late reads those of its getter's arguments then, when it calls
the getter (`lateGetter`, #191). -/
def lateLocs (prog : Program) : Expr → CheckM (List Place)
  | .place p => pure [p]
  | e@(.call f args) | e@(.withDrops (.call f args) _ _ _) =>
    if lateGetter prog f then lateLocsList prog args else locsOf prog e
  | e => locsOf prog e

/-- The places that the operands `es` are read from late (`lateLocs`). -/
def lateLocsList (prog : Program) : List Expr → CheckM (List Place)
  | [] => pure []
  | e :: es => do pure ((← lateLocs prog e) ++ (← lateLocsList prog es))
end

/-- The places that `e`, an element of a literal or an argument, reads late
of its own (`lateLocs`). A literal reads only what a literal `[e]` of an
`Int`, the `Int` `e`, reads (#103); one that is an operand is read as
`literalLocs` says (#282) and one inside a literal as `elemLocs` says
(#308). -/
def nestedLocs (prog : Program) : Expr → CheckM (List Place)
  | .list .int [x] => lateLocs prog x
  | .list .. => pure []
  | e => lateLocs prog e

mutual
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
  | .int _ | .bool _ | .str _ => []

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
end

/-- The places that the literal operand `e` reads once every operand of its
operation is evaluated: Mojo builds a literal operand only then (#282), so
what each element reads once it is built (`elemLocs`) is read then, a
literal nested in an element with them and not after its own later
siblings (#308). An operand that is no literal reads none so. -/
def literalLocs (prog : Program) : Expr → CheckM (List Place)
  | .list _ es => do pure (← es.mapM (elemLocs prog)).flatten
  | .withDrops (.list _ es) _ _ _ => do pure (← es.mapM (elemLocs prog)).flatten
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

/-- The places that the first element `e` of an untyped literal is read
from once every element is evaluated: a place itself, or the arguments of
a subscript that Mojo reads late (`lateGetter`), since the getter is called
only then. Any other element is not rechecked, as before #191. -/
def firstElemLocs (prog : Program) : Expr → CheckM (List Place)
  | .place p => pure [p]
  | .call f args => if lateGetter prog f then lateLocsList prog args else pure []
  | _ => pure []

end MojoGrimoire.Check
