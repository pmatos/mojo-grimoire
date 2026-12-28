import MojoGrimoire.Check.Stmt

/-!
Characterization lemmas for the checking of statements
(`MojoGrimoire.Check.checkSimple`), one case at a time
(ADR-2026-12-04-1042). A proof elsewhere reaches the checker through these
lemmas, never through the definition of the function.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The value of `return e` is checked as any other expression unless `e`
is a variable. -/
theorem checkReturnValue_other (prog : Program) {e : Expr} (other : ∀ x, e ≠ .place (.var x)) :
    checkReturnValue prog e = checkExpr prog e := by
  unfold checkReturnValue
  split
  · exact absurd rfl (other _)
  · rfl

/-- A `return` with no value needs the result type `None` and no result
origin, and leaves the function. -/
theorem checkSimple_ret_none (prog : Program) (sig : FunDecl) :
    checkSimple prog sig (.ret none) = (do
      unless sig.result == .noneType do throw (CheckError.typeMismatch sig.result .noneType)
      if sig.origin.isSome then throw (CheckError.escapingReference sig.name)
      leaveReturn prog) := rfl

/-- `return e` in a function that returns no reference checks `e` at the
result type and leaves the function. An initializer assigns `e` to its
receiver instead, and a function with a named result rejects it once it is
checked. -/
theorem checkSimple_ret_some (prog : Program) {sig : FunDecl} (e : Expr) (origin : sig.origin = none) :
    checkSimple prog sig (.ret (some e)) = (do
      match sig.resultOut with
      | some out => do
        checkInitValue prog out.ty e (checkReturnValue prog e)
        throw (CheckError.invalidReturn sig.name)
      | none =>
        if sig.result == .noneType && sig.params.head?.any (·.conv == .out) then
          checkAssign prog (.var "self") e
        else
          checkInitValue prog sig.result e (checkReturnValue prog e)
      leaveReturn prog) := by
  simp only [checkSimple, origin]
  cases sig.resultOut <;> rfl

/-- An assignment is checked by `checkAssign`. -/
theorem checkSimple_assign (prog : Program) (sig : FunDecl) (p : Place) (e : Expr) :
    checkSimple prog sig (.assign p e) = checkAssign prog p e := rfl

/-- A declaration of the discard pattern `_` with no value checks only that
its type is known and may be declared. -/
theorem checkSimple_discard_none (prog : Program) (sig : FunDecl) (t : Ty) :
    checkSimple prog sig (.decl "_" t none) = (do
      if t == .unknown then throw (CheckError.unknownVariable "_")
      rejectTypeName prog t
      unless declarableTy prog t do throw (typeError prog t)) := rfl

/-- A declaration of `_` with a value checks its type, then the value,
which it neither copies nor moves when that is a place. -/
theorem checkSimple_discard_some (prog : Program) (sig : FunDecl) (t : Ty) (e : Expr) :
    checkSimple prog sig (.decl "_" t (some e)) = (do
      rejectTypeName prog t
      unless declarableTy prog t do throw (typeError prog t)
      checkInitValue prog t e (checkExprAs prog true e)) := rfl

/-- A variable target is no subscript of a prelude name, so rejecting one
passes it. -/
theorem rejectSubscriptTarget_var (prog : Program) (x : Name) :
    rejectSubscriptTarget prog (.var x) = pure () := rfl

/-- Rejecting the assignment target `p` is the first step of the checking
of an assignment: a proof reaches it through this lemma rather than by
unfolding `checkAssign` (ADR-2026-12-04-1042). -/
theorem checkAssign_eq (prog : Program) (p : Place) (e : Expr) :
    checkAssign prog p e = (do
      if let .var x := p then
        if declarationTarget prog x then
          if (← findVar x).isNone then rejectDeclaration prog x e
        else if (← findVar x).isNone && !augmentsSelf x e then checkAlone prog e
      rejectSubscriptTarget prog p
      let value := checkExprAs prog false e false (some p)
      rejectSetterOnly prog p
      if let some g ← valueSubscript prog p then
        return ← assignGetter prog p g fun t => checkInitValue prog t e value
      if let some base ← rangeIndexBase prog p then
        -- A lane setter types the value before it requires a mutable
        -- receiver. A direct range subscript has no setter at all.
        return ← rejectAfter (do
          checkIndices prog p
          if base.isNum then checkInitValue prog base e value) (.immutablePlace p)
      let k ← mark
      checkIndices prog (← bareIntElemIndices prog p)
      let located ← mark
      if let .field q m := p then
        if (← operandTy prog (.place q)).any (fixedMember prog · m) then throw (.immutablePlace p)
      if let .var x := p then
        let v ← lookup x
        if isView v.ty && v.access != .owned then return ← assignView prog v e
        if let (true, .alias os ..) := (isIterator v.ty, v.access) then
          -- Rebinding changes the iterator snapshot, never the source list.
          -- Both direction and origin are part of the iterator type.
          let t ← checkExprAs prog true e
          expect v.ty t
          unless (← locOf prog e).map (·.1) == some os do throw (.typeMismatch v.ty t)
          setVar { v with uninit := [], moved := [] }
          return
      else unless ← throughGetter prog p do let _ ← placeTy prog p
      requireMutable p
      if listUnknown e || (wrongIntLiteral e).isSome then
        checkInitValue prog (← placeTy prog p) e value
      else
        convertLiteral prog (← placeTy prog p) e
        withStanding (standingLiteral e) <| typedFirst (valueOwn prog e) <| copyLast do
          let t ← tryCatch value fun err => do
            if err matches .implicitCopy _ && e matches .call .. | .method .. then
              expect (← placeTy prog p) (← tryCatch (checkExprAs prog true e) fun _ => throw err)
            throw err
          let wanted ← placeTy prog p
          unless wanted == t || converts t wanted do throw (misfitOf e wanted t)
          convertPointer prog wanted e
      if let .iteratorArray os := (← lookup (splitPlace p).1).access then
        let vars := (← get).vars
        if (iteratorSources e).any fun q => iteratorOrigins vars q != os then
          let t ← placeTy prog p
          throw (.typeMismatch t t)
      checkConstructed prog p e
      requireUnchanged prog p located
      if let .index q _ := p then
        if (← placeTy prog q).isNum then
          requireUnchanged prog q k
          let is ← intElemIndices prog p
          recheckLocs prog (← is.mapM fun i => do
            pure ((← lateLocs prog i).filter fun q => !dropCovered i q && !dropCovered e q, k))
          is.forM fun i => if i matches .withDrops (.call ..) .. then checkGetterLoad prog none [] i else pure ()
      changePlace prog p
      let (x, path) := splitPlace p
      let v ← lookup x
      if splitPlace.indexed p || v.access matches .alias .. then
        let s ← get
        let _ ← readPlace prog p
        set s
        return
      checkPartEnd prog v path
      let uninit := initPart prog v.uninit v.ty path
      let outside (us : List Path) := us.filter (!path.isPrefixOf ·)
      let pieces := union (outside v.pieces) ((above path v.uninit).flatMap (piecesTo · path))
      let whole := v.access == .constructing && v.name == "self" && !v.moved.contains [] && uninit.isEmpty
      setVar { v with uninit, moved := outside v.moved, held := uninitialize v.held path,
                      touched := union (outside v.touched) (above path v.held),
                      pieces := if whole then pieces.filter (!·.isEmpty) else pieces }
      if holdsPointer v.ty then modify fun s => { s with stale := s.stale.erase x }) := rfl

end MojoGrimoire.Check
