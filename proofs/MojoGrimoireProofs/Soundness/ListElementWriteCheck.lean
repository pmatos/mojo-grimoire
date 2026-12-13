import MojoGrimoireProofs.Check.ListElementWrite
import MojoGrimoireProofs.Soundness.ListElementWrite
import MojoGrimoireProofs.Soundness.ScalarSimple
import MojoGrimoireProofs.Soundness.ListIndexCheck
import MojoGrimoireProofs.Soundness.ScalarMutCheck
import MojoGrimoireProofs.Soundness.StructArgument

/-! The index and the assigned expression supply a scalar list
element destination. This statement retains every existing binding. -/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check
open ScalarCheck ScalarStmtCheck

/-- Looking up an element's type reads the frame and gives the type of
the receiver's elements. -/
theorem listElementTypeReads {prog : Program} {s : Check.State} {x : Name} {v : VarState} {u : Ty}
    (i : Expr) (found : s.vars.find? (·.name == x) = some v) (list : v.ty = .list u) :
    CheckReads (placeTy prog (.index (.var x) i)) s (· = u) := by
  intro c t s' ok
  rw [Check.placeTy_elem (s := {s with changes := c}) found list i] at ok
  cases ok
  exact ⟨rfl, rfl⟩

/-- An assignment to an element of a list variable, no reference, leaves
the variable frame unchanged when every reference bound with `ref` points
into a whole variable. -/
theorem changeListElementReads {prog : Program} {s : Check.State} {x : Name} {v : VarState} {u : Ty}
    (i : Expr) (found : s.vars.find? (·.name == x) = some v) (list : v.ty = .list u)
    (access : ScalarAccess v.access) (whole : Check.RefFacts.VarOrigins s.vars) :
    CheckReads (changePlace prog (.index (.var x) i)) s (fun _ => True) := by
  intro c t s' ok
  have direct := Check.resolvePlace_local (p := .index (.var x) i) found access.notAlias
  have shape := Check.shapeOf_listElement (prog := prog) (s := {s with changes := c}) i found list
  rw [Check.changePlace_known (prog := prog) (s := {s with changes := c}) direct shape (Check.RefFacts.invalidatedBy_varOrigins prog (s := {s with changes := c}) _ whole)] at ok
  cases ok
  exact ⟨rfl, trivial⟩

/-- The extra place-type check of a list element uses the ordinary
subscript type because a list has no struct getter. -/
theorem listElementTypeCheckReads {prog : Program} {s : Check.State} {x : Name} {v : VarState} {u : Ty}
    (i : Expr) (found : s.vars.find? (·.name == x) = some v) (list : v.ty = .list u) :
    CheckReads (do unless ← throughGetter prog (.index (.var x) i) do
      let _ ← placeTy prog (.index (.var x) i)) s (fun _ => True) := by
  intro c a s' ok
  rw [bindOk _ (Check.listAssignmentPath (prog := prog) (s := {s with changes := c}) i found list).2.2] at ok
  exact ((listElementTypeReads (prog := prog) i found list).bind fun _ _ => CheckReads.pure (post := fun _ => True) _ trivial) c a s' ok


/-- Assignment to a list element checks whether the enclosing variable
could be an Int. Since it is a list, that late index recheck is vacuous. -/
theorem skipListIndexRecheck {prog : Program} {s : Check.State} {x : Name} {v : VarState} {u : Ty}
    (i : Expr) (k : Nat) (found : s.vars.find? (·.name == x) = some v) (list : v.ty = .list u) :
    CheckReads (do
      if (← placeTy prog (.var x)) == .int then
        requireUnchanged prog (.var x) k
        recheckPlaces prog [i] [k]) s (fun _ => True) := by
  intro c a s' ok
  have ty : (placeTy prog (.var x)).run {s with changes := c} = .ok (.list u, {s with changes := c}) :=
    list ▸ Check.placeTy_found found
  rw [bindOk _ ty] at ok
  cases ok
  exact ⟨rfl, trivial⟩


/-- The indexed-assignment read checks the list's initialization
and restores the checker's state at the end of the assignment. -/
theorem finishListElementReads {prog : Program} {s : Check.State} {x : Name} {v : VarState} {u : Ty}
    (i : Expr) (found : s.vars.find? (·.name == x) = some v) (list : v.ty = .list u)
    (access : ScalarAccess v.access) :
    CheckReads (do
      let _ ← lookup x
      let next ← get
      set { next with interior := s.interior }
      let _ ← readPlace prog (.index (.var x) i)
      set next) s (fun _ => Strict s → initialized v.uninit [] = true) := by
  intro c a after ok
  let next := {s with changes := c}
  have lookup : (Check.lookup x).run next = .ok (v, next) := lookup_found found
  have getState : (get : CheckM State).run next = .ok (next, next) := rfl
  have restore : (set { next with interior := s.interior } : CheckM Unit).run next = .ok ((), next) := rfl
  rw [bindOk _ lookup, bindOk _ getState, bindOk _ restore] at ok
  obtain ⟨_, mid, read, last⟩ := bind_ok ok
  obtain ⟨_, _, init⟩ := elemPlaceReads (prog := prog) i found access list c _ mid read
  change Except.ok (ε := CheckError) ((), next) = .ok (a, after) at last
  have final : after = next := (congrArg Prod.snd (Except.ok.inj last)).symm
  exact ⟨by rw [final], init⟩

/-- A successful assignment to an element of a present list local checks
the index and the right-hand side at their respective scalar types,
requires the list to be initialized on a live path, and keeps the frame. -/
theorem checkedListElementAssignPresent {prog : Program} {fd : FunDecl} {s s' : Check.State}
    {L R : List Name} {P : List (Name × Ty)} {x : Name} {i e : Expr} {v : VarState} {u : Ty}
    (mode : ScalarMode s) (fragment : OpFunctions prog) (locals : ScalarVars L R P s.vars)
    (found : s.vars.find? (·.name == x) = some v) (list : v.ty = .list u)
    (index : opExpr prog P i = true) (indexUses : opListUses prog L R i = true)
    (rhs : opExpr prog P e = true) (rhsUses : opListUses prog L R e = true)
    (ok : (checkSimple prog fd (.assign (.index (.var x) i) e)).run s = .ok ((), s')) :
    s' = {s with changes := s'.changes} ∧
      ScalarTypedAs prog (Strict s) s.vars i .int ∧ ScalarTypedAs prog (Strict s) s.vars e u ∧
      v.access ≠ .readOnly ∧ (Strict s → initialized v.uninit [] = true) := by
  have checkedIndex : ∀ ref, CheckReads (checkExprAs prog ref i) s
      (ScalarTypedAs prog (Strict s) s.vars i) :=
    checkedScalarExpr ⟨mode.phase, mode.quiet⟩ fragment locals.noTemps locals.access index indexUses
  have noList : ∀ t es, i ≠ .list t es := by intro _ _ eq; subst i; simp [opExpr] at index
  have noString : ∀ t, i ≠ .str t := by intro _ eq; subst i; simp [opExpr] at index
  have bindIf {α β : Type} (guard : Prop) [Decidable guard] (a b : CheckM α) (next : α → CheckM β) :
      ((if guard then a else b) >>= next) =
        (if guard then a >>= next else b >>= next) := by
    split <;> rfl
  have access := locals.access.notScalarAccess (List.mem_of_find?_eq_some found) (by rw [list]; simp)
  have change := changeListElementReads (prog := prog) i found list access locals.access.varOrigins
  have finish := finishListElementReads (prog := prog) i found list access
  rw [Check.checkSimple_listElemPrefix fd i e found list] at ok
  simp only [scalarExprModes (opArg_of_expr rhs),
    ScalarAssign.scalarConstructed fragment rhs, pure_bind] at ok
  have checkedRhs := ScalarAssign.assignmentValueReads (listElementTypeReads (prog := prog) i found list)
    (checkedScalarExpr mode fragment locals.noTemps locals.access rhs rhsUses false)
  suffices safe : CheckReads ((do
      checkIndices prog (.index (.var x) i)
      let typeCheck : CheckM Unit := do
        unless ← throughGetter prog (.index (.var x) i) do let _ ← placeTy prog (.index (.var x) i)
      typeCheck
      requireMutable (.index (.var x) i)
      typedFirst (valueOwn prog e) <| copyLast do
        let t ← tryCatch (checkExpr prog e) fun err => do
          if err matches .implicitCopy _ && e matches .call .. | .method .. then
            expect (← placeTy prog (.index (.var x) i)) (← tryCatch (checkExprAs prog true e) fun _ => throw err)
          throw err
        expect (← placeTy prog (.index (.var x) i)) t
      let recheck : CheckM Unit := do
        if (← placeTy prog (.var x)) == .int then
          requireUnchanged prog (.var x) s.changes.length
          recheckPlaces prog [i] [s.changes.length]
      recheck
      changePlace prog (.index (.var x) i)
      let _ ← lookup x
      let next ← get
      set { next with interior := s.interior }
      let _ ← readPlace prog (.index (.var x) i)
      set next) : CheckM Unit) s (fun _ =>
        ScalarTypedAs prog (Strict s) s.vars i .int ∧ ScalarTypedAs prog (Strict s) s.vars e u ∧
        v.access ≠ .readOnly ∧ (Strict s → initialized v.uninit [] = true)) by
    apply safe s.changes () s'
    cases e <;> first
      | (simp [opExpr] at rhs; done)
      | (simp only [bind_assoc, bindIf, listUnknown, wrongIntLiteral, Option.isSome_none, Bool.or_false,
          Bool.false_eq_true, ite_false, pure_bind, checkExpr] at ok ⊢
         cases s
         exact ok)
  apply CheckReads.bind (elemIndicesReads mode found list noList noString checkedIndex)
  intro _ typedIndex
  have typeCheck := listElementTypeCheckReads (prog := prog) i found list
  have mutable := requireMutableReads (.index (.var x) i) .call s
  apply CheckReads.bind typeCheck
  intro _ _
  apply CheckReads.bind mutable
  intro _ writable
  apply CheckReads.bind checkedRhs
  intro _ typedRight
  apply CheckReads.bind (skipListIndexRecheck (prog := prog) i s.changes.length found list)
  intro _ _
  apply CheckReads.bind change
  intro _ _
  exact finish.weaken fun _ init => ⟨typedIndex, typedRight, canChange_readOnly (writable v found), init⟩


/-- An accepted list-element assignment writes the chosen scalar element
and keeps the rest of the scope and the checker's variable state. -/
theorem checkedListElementAssign {prog : Program} {fd : FunDecl} {s s' : Check.State}
    {L R : List Name} {P : List (Name × Ty)} {x : Name} {i e : Expr} {res : Ty}
    (mode : ScalarMode s) (fragment : OpFunctions prog) (locals : ScalarVars L R P s.vars)
    (inL : x ∈ L) (notP : P.lookup x = none)
    (index : opExpr prog P i = true) (indexUses : opListUses prog L R i = true)
    (rhs : opExpr prog P e = true) (rhsUses : opListUses prog L R e = true)
    (ok : (checkSimple prog fd (.assign (.index (.var x) i) e)).run s = .ok ((), s')) :
    CheckedScalarStmt prog L R P res (.assign (.index (.var x) i) e) s s' := by
  cases found : s.vars.find? (·.name == x) with
  | none =>
    obtain ⟨err, failed⟩ := Check.checkSimple_listElemMissing (prog := prog) fd i e found
    rw [failed] at ok
    cases ok
  | some v =>
    have name : v.name = x := eq_of_beq (List.find?_some (p := fun v : VarState => v.name == x) found)
    obtain ⟨access, u, list, scalar⟩ :=
      locals.access.list (List.mem_of_find?_eq_some found) (name ▸ inL) (by rwa [name])
    obtain ⟨state, typedIndex, typedValue, writable, init⟩ :=
      checkedListElementAssignPresent mode fragment locals found list index indexUses rhs rhsUses ok
    rw [state]
    exact .ofScope locals rfl (fun live => RunsStmt.assignElem found access writable list scalar (init live)
      (typedIndex.strict live) (typedValue.strict live)) (ScalarChanges.unchanged _) rfl rfl rfl

end MojoGrimoire.Soundness
