import MojoGrimoire.Check.Stmt

/-!
Characterization lemmas for the checking of statements
(`MojoGrimoire.Check.checkSimple`), one case at a time
(ADR-2026-12-04-1042). A proof elsewhere reaches the checker through these
lemmas, never through the definition of the function.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- An assignment to a variable `x` never rejects because its value reads
`x` as the left operand of a binary operator: the place `x` has plain
indices, so `rejectBinarySelf` leaves `x` to `checkIndices`, which finds no
index. -/
theorem rejectBinarySelf_var (prog : Program) (x : Name) (e : Expr) :
    rejectBinarySelf prog (.var x) e = pure () := by
  cases e with
  | binary _ lhs _ =>
    cases lhs <;>
      simp only [rejectBinarySelf, plainIndices, Bool.not_true, Bool.and_false,
        Bool.false_eq_true, ↓reduceIte]
  | int _ | bool _ | str _ | place _ | transfer _ | copy _ | call _ _ | method _ _ _
  | unary _ _ | list _ _ | listInit _ _ | withDrops _ _ _ _ | temp _ _ | funRef _ | callValue _ _ _ => rfl

/-- The value of `return e` is checked as any other expression unless `e`
is a variable. -/
theorem checkReturnValue_other (prog : Program) {e : Expr} (other : ∀ x, e ≠ .place (.var x)) :
    checkReturnValue prog e = checkExpr prog e := by
  unfold checkReturnValue
  split
  · exact absurd rfl (other _)
  · rfl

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
      rejectSubscriptTarget prog p
      let value := checkExprAs prog false e false (some p)
      rejectSetterOnly prog p
      if let some g ← valueSubscript prog p then
        return ← assignGetter prog p g fun t => checkInitValue prog t e value
      let k ← mark
      let before := (← get).interior
      rejectBinarySelf prog p e
      checkIndices prog p
      unless ← throughGetter prog p do let _ ← placeTy prog p
      requireMutable p
      if listUnknown e || (wrongIntLiteral e).isSome then
        checkInitValue prog (← placeTy prog p) e value
      else typedFirst (valueOwn prog e) <| copyLast do
        let t ← tryCatch value fun err => do
          if err matches .implicitCopy _ && e matches .call .. | .method .. then
            expect (← placeTy prog p) (← tryCatch (checkExprAs prog true e) fun _ => throw err)
          throw err
        expect (← placeTy prog p) t
      checkConstructed prog p e
      if let .index q i := p then
        if (← placeTy prog q) == .int then
          requireUnchanged prog q k
          recheckPlaces prog [i] [k]
      changePlace prog p
      let (x, path) := splitPlace p
      let v ← lookup x
      if splitPlace.indexed p || v.access matches .alias .. then
        let s ← get
        set { s with interior := before }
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
                      pieces := if whole then pieces.filter (!·.isEmpty) else pieces }) := rfl

end MojoGrimoire.Check
