import MojoGrimoireProofs.Check.ListElementWrite
import MojoGrimoireProofs.Soundness.ListElementWrite
import MojoGrimoireProofs.Soundness.ScalarSimple
import MojoGrimoireProofs.Soundness.ListIndexCheck
import MojoGrimoireProofs.Soundness.ScalarAssignCheck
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
  have shape := Check.shapeOf_listElement (prog := prog) (s := {s with changes := c}) i found list
  rw [Check.changePlace_known (prog := prog) (p := .index (.var x) i) (shape := (x, [.listElem]))
    (s := {s with changes := c}) found access.notAlias shape rfl
    (Check.RefFacts.invalidatedBy_varOrigins _ (s := {s with changes := c}) whole)] at ok
  cases ok
  exact ⟨rfl, trivial⟩

/-- A list element is reached through no getter. -/
theorem listElementGetterReads {prog : Program} {s : Check.State} {x : Name} {v : VarState} {u : Ty}
    (i : Expr) (found : s.vars.find? (·.name == x) = some v) (list : v.ty = .list u) :
    CheckReads (throughGetter prog (.index (.var x) i)) s (· = false) := by
  intro c a s' ok
  rw [(Check.listAssignmentPath (prog := prog) (s := {s with changes := c}) i found list).2.2] at ok
  cases ok
  exact ⟨rfl, rfl⟩

/-- The type of a list variable is read without a change. -/
theorem listTypeReads {prog : Program} {s : Check.State} {x : Name} {v : VarState} {u : Ty}
    (found : s.vars.find? (·.name == x) = some v) (list : v.ty = .list u) :
    CheckReads (placeTy prog (.var x)) s (· = .list u) := by
  intro c a s' ok
  rw [Check.placeTy_found (s := {s with changes := c}) found] at ok
  cases ok
  exact ⟨rfl, list⟩

/-- Looking up a variable in scope gives its state. -/
theorem foundReads {s : Check.State} {x : Name} {v : VarState} (found : s.vars.find? (·.name == x) = some v) :
    CheckReads (lookup x) s (· = v) := by
  intro c a s' ok
  rw [lookup_found (s := {s with changes := c}) found] at ok
  cases ok
  exact ⟨rfl, rfl⟩

/-- The indexed-assignment read checks the list's initialization
and restores the checker's state at the end of the assignment. -/
theorem finishListElementReads {prog : Program} {s : Check.State} {x : Name} {v : VarState} {u : Ty}
    (i : Expr) (found : s.vars.find? (·.name == x) = some v) (list : v.ty = .list u)
    (access : ScalarAccess v.access) :
    CheckReads (do
      let _ ← lookup x
      let next ← get
      let _ ← readPlace prog (.index (.var x) i)
      set next) s (fun _ => Strict s → initialized v.uninit [] = true) := by
  intro c a after ok
  let next := {s with changes := c}
  have lookup : (Check.lookup x).run next = .ok (v, next) := lookup_found found
  have getState : (get : CheckM State).run next = .ok (next, next) := rfl
  rw [bindOk _ lookup, bindOk _ getState] at ok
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
  have checkedIndex : ∀ k ref, CheckReads (checkExprAs prog ref i) (booked s k)
      (ScalarTypedAs prog (Strict s) s.vars i) := fun k =>
    checkedScalarExpr (s := booked s k) ⟨mode.phase, mode.quiet⟩ fragment locals.noTemps locals.access index indexUses
  have noList : ∀ t es, i ≠ .list t es := by intro _ _ eq; subst i; simp [opExpr] at index
  have noString : ∀ t, i ≠ .str t := by intro _ eq; subst i; simp [opExpr] at index
  have access := locals.access.notScalarAccess (List.mem_of_find?_eq_some found) (by rw [list]; simp)
  have change := changeListElementReads (prog := prog) i found list access locals.access.varOrigins
  have finish := finishListElementReads (prog := prog) i found list access
  have plainElem : holdsPointer u = false := by
    rcases locals.access.listScalar (List.mem_of_find?_eq_some found) list with rfl | rfl <;> rfl
  have noLiteral : listUnknown e = false ∧ wrongIntLiteral e = none := by
    cases e <;> first | (simp [opExpr] at rhs; done) | exact ⟨rfl, rfl⟩
  rw [Check.checkSimple_listElemPrefix fd i e found list] at ok
  simp only [scalarExprModes (opArg_of_expr rhs), noLiteral.1, noLiteral.2, Option.isSome_none, Bool.or_false,
    Bool.false_eq_true, ↓reduceIte] at ok
  revert ok
  refine fun ok => (?_ : CheckReads _ s (fun _ =>
    ScalarTypedAs prog (Strict s) s.vars i .int ∧ ScalarTypedAs prog (Strict s) s.vars e u ∧
      v.access ≠ .readOnly ∧ (Strict s → initialized v.uninit [] = true))) s.changes () s' ok
  apply CheckReads.bind (elemIndicesReads mode found list
    (locals.access.listScalar (List.mem_of_find?_eq_some found) list) noList noString (fun _ h => ScalarCheck.typed_fixedIn (.inr (opExpr_notConstruct index)) h) checkedIndex)
  intro _ typedIndex
  apply CheckReads.bind (markReads s)
  intro _ _
  apply CheckReads.bind (listElementGetterReads (prog := prog) i found list)
  rintro _ rfl
  simp only [Bool.false_eq_true, ↓reduceIte]
  apply CheckReads.bind (listElementTypeReads (prog := prog) i found list)
  intro _ _
  apply CheckReads.bind (requireMutableReads (.index (.var x) i) .call s)
  intro _ writable
  apply CheckReads.bind (listElementTypeReads (prog := prog) i found list)
  rintro _ rfl
  apply CheckReads.bind (convertLiteral_reads prog _ e s)
  intro _ _
  apply CheckReads.bind (standingReads (ScalarAssign.assignmentValueReads
    (Q := ScalarTypedAs prog (Strict s) s.vars e) (fun t typed => ?_)
    plainElem
    (listElementTypeReads (prog := prog) (s := booked s ⟨s.slotted, s.slotFrom, standingLiteral e, s.owed⟩) i found list)
    (checkedScalarExpr (s := booked s _) ⟨mode.phase, mode.quiet⟩ fragment locals.noTemps locals.access rhs rhsUses false)))
  · intro _ typedRight
    apply CheckReads.bind (foundReads found)
    intro w same
    split
    · next arr => rw [same] at arr; rw [arr] at access; simp [ScalarAccess] at access
    apply CheckReads.bind (ScalarAssign.constructedReads prog _ e s)
    intro _ _
    apply CheckReads.bind (CheckReads.ofReadOnly (Check.requireUnchanged_readonly prog _ _) s)
    intro _ _
    apply CheckReads.bind (listTypeReads (prog := prog) found list)
    rintro _ rfl
    simp only [Ty.isNum, Bool.false_eq_true, ↓reduceIte]
    apply CheckReads.bind change
    intro _ _
    exact finish.weaken fun _ init => ⟨typedIndex, typedRight, canChange_readOnly (writable v found), init⟩
  · exact fixedTy_value (typed.valueTy (opExpr_notConstruct rhs))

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
