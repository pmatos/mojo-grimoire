import MojoGrimoireProofs.Check.ElaborationSlots
import MojoGrimoireProofs.Check.ElaborationLiveness

/-!
The checker records the destruction of an owned field at its exact path.
Every successful destruction leaves bindings with a different root name in
their original state. This also applies when an expression uses its scheduled
cleanup to replace a value through a mutable reference. In ordinary functions
all owned slots are roots, so live source variables survive these cleanups.
-/

namespace MojoGrimoire.Check.ElaborationFrame

open MojoGrimoire.Core MojoGrimoire.Elab SlotPreservation ExpressionLiveness

/-- The state of the owner after removing the part at `path`. An enclosing
whole value becomes touched, descendants become uninitialized, and held siblings survive. -/
def movedPart (p : Program) (v : VarState) (path : Path) : VarState :=
  {v with
    uninit := uninitialize v.uninit path
    moved := path :: v.moved
    held := initPart p v.held v.ty path
    touched := touchedAfterMove v path
    pieces := v.pieces.filter (!path.isPrefixOf ·)}

/-- Whether the path and its descendants form a destructible value according
to the same field-assembly rule used at scope exit. -/
def mayEndPart (p : Program) (v : VarState) (path : Path) : Bool :=
  !cannotEndPart p v path

/-- Recording a move replaces only the innermost matching variable, including
when other declarations shadow variables beneath it. -/
theorem move_visible (p : Program) (s : State) (v : VarState) (q : Place) (path : Path) (before after : List VarState)
    (parts : splitPlace q = (v.name, path)) (skip : ∀ a ∈ before, a.name ≠ v.name) :
    (markMoved p q).run {s with vars := before ++ v :: after} =
      .ok ((), {s with vars := before ++ movedPart p v path :: after}) := by
  have empty : before.find? (·.name == v.name) = none := by simpa using skip
  simp [markMoved, lookup, findVar, parts, empty, setVar]
  change pure ((), {s with vars := setVar.go (movedPart p v path) (before ++ v :: after)}) = _
  rw [replace_visible v (movedPart p v path) rfl before after skip]
  rfl

/-- The complete state of the innermost binding of `x`, if it exists. -/
def visible (x : Name) (s : State) := s.vars.find? (·.name == x)

/-- Every successful execution of the checker action preserves the observed binding. -/
def Keeps (x : Name) {α : Type} (m : CheckM α) : Prop :=
  ∀ s a t, m.run s = .ok (a,t) → visible x t = visible x s

theorem Keeps.pure (x : Name) {α : Type} (a : α) : Keeps x (pure a : CheckM α) := by
  intro s b t h; cases h; rfl

theorem Keeps.get (x : Name) : Keeps x (get : CheckM State) := by
  intro s b t h; cases h; rfl

theorem Keeps.throw (x : Name) (e : CheckError) {α : Type} : Keeps x (throw e : CheckM α) := by
  intro s b t h; cases h

theorem Keeps.lift (x : Name) {α : Type} (m : Except CheckError α) : Keeps x (liftM m : CheckM α) := by
  intro s b t h; cases m <;> cases h; rfl

theorem Keeps.bind (x : Name) {α β : Type} {m : CheckM α} {k : α → CheckM β} (hm : Keeps x m)
    (hk : ∀ a, Keeps x (k a)) : Keeps x (m >>= k) := by
  intro s b t h
  cases e : m.run s with
  | error err => rw [StateT.run_bind, e] at h; cases h
  | ok pair => rcases pair with ⟨a,u⟩; rw [StateT.run_bind, e] at h; exact (hk a u b t h).trans (hm s a u e)

theorem Keeps.ite (x : Name) {α : Type} (P : Prop) [Decidable P] (m n : CheckM α)
    (hm : Keeps x m) (hn : Keeps x n) : Keeps x (if P then m else n) := by
  split <;> assumption

theorem Keeps.throwBind (x : Name) {α β : Type} (e : CheckError) (k : α → CheckM β) :
    Keeps x ((MonadExceptOf.throw e : CheckM α) >>= k) := by intro s z t h; cases h

theorem lookup_keeps (x y : Name) : Keeps x (lookup y) := by
  intro s v t h
  cases f : s.vars.find? (·.name == y) with
  | none => simp [lookup, findVar, f] at h; cases h
  | some w => simp [lookup, findVar, f] at h; cases h; rfl

theorem setVar_other (x : Name) (v : VarState) (other : v.name ≠ x) (vs : List VarState) :
    (setVar.go v vs).find? (·.name == x) = vs.find? (·.name == x) := by
  induction vs with
  | nil => rfl
  | cons a rest ih =>
    by_cases h : a.name = v.name
    · simp [setVar.go, h, other]
    · by_cases ax : a.name = x <;> simp [setVar.go, h, ax, Ne.symm other, ih]

theorem markMoved_keeps (p : Program) (x : Name) (q : Place) (other : (splitPlace q).1 ≠ x) :
    Keeps x (markMoved p q) := by
  intro s a t h
  cases found : s.vars.find? (·.name == (splitPlace q).1) with
  | none => simp [markMoved, lookup, findVar, found] at h; cases h
  | some v =>
    have name : v.name = (splitPlace q).1 := by simpa using List.find?_some found
    simp [markMoved, lookup, findVar, found, setVar] at h
    cases h
    apply setVar_other
    exact name ▸ other

theorem flowThrow_keeps (x : Name) (k : Stage) (e : CheckError) : Keeps x (flowThrowAt k e) := by
  unfold flowThrowAt flowCheckAt
  apply Keeps.bind _ (Keeps.get _); intro s
  split <;> first | exact Keeps.throw _ _ | exact Keeps.pure _ _

theorem checkPartEnd_keeps (p : Program) (x : Name) (v : VarState) (path : Path) : Keeps x (checkPartEnd p v path) := by
  unfold checkPartEnd
  repeat' first | exact flowThrow_keeps _ _ _ | exact Keeps.pure _ _ | dsimp only | split

theorem noOwnOrigin_keeps (x : Name) (q : Place) : Keeps x (noOwnOrigin q) := by
  unfold noOwnOrigin
  split
  · exact Keeps.pure _ _
  · exact Keeps.bind _ (lookup_keeps _ _) (fun _ => Keeps.pure _ _)

theorem keeps_forIn (x : Name) {α β : Type} (ls : List α) (init : β) (f : α → β → CheckM (ForInStep β))
    (step : ∀ a ∈ ls, ∀ b, Keeps x (f a b)) : Keeps x (forIn ls init f) := by
  induction ls generalizing init with
  | nil => exact Keeps.pure _ _
  | cons a rest ih =>
    rw [List.forIn_cons]
    apply Keeps.bind _ (step _ List.mem_cons_self _); intro z
    cases z with
    | done b => exact Keeps.pure _ _
    | yield b => exact ih _ fun e h => step e (List.mem_cons_of_mem _ h)

theorem requireInit_keeps (x : Name) (v : VarState) (p : Place) : Keeps x (requireInit v p) := by
  unfold requireInit
  exact Keeps.ite _ _ _ _ (Keeps.pure _ _) (flowThrow_keeps _ _ _)

/-- The target that an assignment names changes no destruction of a place
that is no element: only an element it replaces ends in place. -/
theorem checkDrop_target_irrelevant (p : Program) (q : Place) (conditional : Bool)
    (target : Option Place) (idx : splitPlace.indexed q = false) :
    checkDrop p q conditional target = checkDrop p q conditional := by
  simp only [checkDrop_steps, idx, Bool.false_and, Bool.false_eq_true, ite_false]

/-- Each slot in the list is a whole variable. -/
def AllRoots (ps : List Place) : Prop := ∀ q ∈ ps, ∃ y, q = .var y

theorem allRoots_union (a b : List Place) (ha : AllRoots a) (hb : AllRoots b) : AllRoots (union a b) := by
  intro q h
  simp only [union, List.mem_append, List.mem_filter] at h
  exact h.elim (ha q) (fun pair => hb q pair.1)

mutual
theorem declared_roots (s : Stmt) : AllRoots (declared s) := by
  match s with
  | .decl x t e =>
    unfold declared
    split
    · intro q h; exact ⟨x, List.mem_singleton.mp h⟩
    · intro q h; cases h
  | .ifElse _ a b => exact allRoots_union _ _ (declaredBlock_roots a) (declaredBlock_roots b)
  | .whileLoop _ a => exact declaredBlock_roots a
  | .pass | .loopExit _ | .refDecl .. | .assign .. | .expr .. | .discard .. | .print .. | .ret ..
  | .drop .. | .dropIfPresent .. =>
    intro q h; cases h
termination_by structural s

theorem declaredBlock_roots (ss : List Stmt) : AllRoots (declaredBlock ss) := by
  match ss with
  | [] => intro q h; cases h
  | s :: rest => exact allRoots_union _ _ (declared_roots s) (declaredBlock_roots rest)
termination_by structural ss
end

/-- The owned slots passed to the actual ordinary-function body elaborator
are all whole variables, including its generated temporary declarations. -/
theorem function_owned_roots (params : List Param) (body : List Stmt) :
    AllRoots (union (ownedParams params).reverse (declaredBlock body).reverse) := by
  apply allRoots_union
  · intro q h
    simp only [List.mem_reverse, ownedParams, paramSlots, List.mem_map] at h
    obtain ⟨param, _, eq⟩ := h
    exact ⟨param.name, eq.symm⟩
  · intro q h; exact declaredBlock_roots body q (List.mem_reverse.mp h)

theorem AllRoots.canonical {owned : List Place} (roots : AllRoots owned) (x : Name) (q : Place) (mem : q ∈ owned)
    (root : (splitPlace q).1 = x) : q = .var x := by
  obtain ⟨y, rfl⟩ := roots q mem
  exact congrArg Place.var root

/-- A source variable with root `x` cannot name a generated temporary. -/
theorem other_temp (x : Name) (ordinary : isTempName x = false) (q : Place) (root : (splitPlace q).1 = x) (k : Nat) :
    q ≠ .var (tempName k) := by
  intro eq
  rw [eq] at root
  change tempName k = x at root
  rw [← root, isTempName_tempName] at ordinary
  cases ordinary

theorem stmt_drop (p : Program) (sig : FunDecl) (q : Place) (conditional : Bool) :
  checkStmt p sig (if conditional then .dropIfPresent q else .drop q) = checkDrop p q conditional := by
  cases conditional <;> rw [checkStmt]
  all_goals first | rfl | intro _ _ _ h; cases h | intro _ _ h; cases h

end MojoGrimoire.Check.ElaborationFrame
