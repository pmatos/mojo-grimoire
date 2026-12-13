import MojoGrimoire.Check.PlaceCases
import MojoGrimoire.Check.ElaborationSlots
import MojoGrimoire.Check.ElaborationLiveness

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
    touched := union (v.touched.filter fun c => (c == path && !path.isEmpty) || !path.isPrefixOf c) (above path v.held)
    pieces := v.pieces.filter (!path.isPrefixOf ·)}

/-- Whether the path and its descendants form a destructible value according
to the same field-assembly rule used at scope exit. -/
def mayEndPart (p : Program) (v : VarState) (path : Path) : Bool :=
  let ts := (if (above path v.touched).isEmpty then [] else [[]]) ++ atOrBelow path v.touched
  !cannotEnd p (partTy p v.ty path) (partsWithin path v.uninit) (atOrBelow path v.moved)
    (partsWithin path v.held) ts (atOrBelow path v.pieces) 0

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

/-- A well-typed owned or mutable part is destroyed in the type and flow
phases when its pieces can end and a strict destruction finds it initialized.
The whole resulting state is explicit, for any depth of field nesting. -/
theorem drop_visible (p : Program) (s : State) (v : VarState) (q : Place) (path : Path) (before after : List VarState)
    (parts : splitPlace q = (v.name, path)) (skip : ∀ a ∈ before, a.name ≠ v.name) (stage : s.phase ≠ .inst)
    (t : Ty) (typed : (placeTy p q).run {s with vars := before ++ v :: after} = .ok (t, {s with vars := before ++ v :: after}))
    (notIndex : splitPlace.indexed q = false) (own : (v.access matches .alias ..) = false) (canChange : v.access.canChange = true)
    (conditional : Bool) (ready : (conditional || initialized v.uninit path) = true) (ending : mayEndPart p v path = true) :
    (checkDrop p q conditional).run {s with vars := before ++ v :: after} =
      .ok ((), {s with vars := before ++ movedPart p v path :: after}) := by
  have ph : (s.phase == .inst) = false := by cases h : s.phase <;> first | rfl | exact False.elim (stage h)
  have empty : before.find? (·.name == v.name) = none := by simpa using skip
  have found : (lookup v.name).run {s with vars := before ++ v :: after} =
      pure (v, {s with vars := before ++ v :: after}) := by simp [lookup, findVar, empty]
  have typed' : (placeTy p q).run {s with vars := before ++ v :: after} = pure (t, {s with vars := before ++ v :: after}) := typed
  have ready' : conditional = true ∨ initialized v.uninit path = true := by simpa using ready
  simp [mayEndPart] at ending
  simp [checkDrop, dropCall, ph, typed', parts, found, noOwnOrigin, notIndex, canChange, ready', checkPartEnd, ending]
  split
  · rename_i h; cases hv : v.access <;> simp [hv] at own h
  · exact move_visible p s v q path before after parts skip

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

theorem rejectLackedMember_keeps (p : Program) (x : Name) (a : Place) (m : Name) :
    Keeps x (rejectLackedMember p a m) := by
  intro s v t h
  rw [rejectLackedMember_readOnly p a m s t v h]

theorem placeTy_keeps (p : Program) (x : Name) (a : Place) : Keeps x (placeTy p a) := by
  match a with
  | .var y => exact Keeps.bind _ (lookup_keeps x y) fun _ => Keeps.pure _ _
  | .field a f =>
    rw [placeTy_field]
    exact Keeps.bind _ (rejectLackedMember_keeps p x a f) fun _ =>
      Keeps.bind _ (placeTy_keeps p x a) fun _ => Keeps.lift _ _
  | .index a _ => exact Keeps.bind _ (placeTy_keeps p x a) fun _ => Keeps.lift _ _
  | .transferred a => exact placeTy_keeps p x a
termination_by structural a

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

theorem instRecord_keeps (x : Name) (e : InstEvent) : Keeps x (instRecord e) := by
  intro s a t h
  cases ha : s.allChecks <;> cases hp : (s.phase == .inst) <;> cases e <;> simp [instRecord, ha, hp] at h <;> cases h <;> rfl

theorem dropCall_keeps (p : Program) (x : Name) (q : Place) : Keeps x (dropCall p q) := by
  unfold dropCall
  apply Keeps.bind _ (Keeps.get _); intro s
  split
  · apply Keeps.bind _ (placeTy_keeps _ _ _); intro t
    split <;> first | exact instRecord_keeps _ _ | exact Keeps.pure _ _
  · exact Keeps.pure _ _

theorem flowThrow_keeps (x : Name) (k : Stage) (e : CheckError) : Keeps x (flowThrowAt k e) := by
  unfold flowThrowAt flowCheckAt
  apply Keeps.bind _ (Keeps.get _); intro s
  split <;> first | exact Keeps.throw _ _ | exact Keeps.pure _ _

theorem checkPartEnd_keeps (p : Program) (x : Name) (v : VarState) (path : Path) : Keeps x (checkPartEnd p v path) := by
  unfold checkPartEnd
  repeat' first | exact flowThrow_keeps _ _ _ | exact Keeps.pure _ _ | dsimp only | split

theorem noOwnOrigin_keeps (x : Name) (q : Place) : Keeps x (noOwnOrigin q) := by
  unfold noOwnOrigin
  exact Keeps.bind _ (lookup_keeps _ _) (fun _ => Keeps.pure _ _)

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

theorem readPlace_keeps (prog : Program) (x : Name) (p : Place) : Keeps x (readPlace prog p) := by
  unfold readPlace
  apply Keeps.bind _ (placeTy_keeps _ _ _); intro t
  apply Keeps.bind _ (lookup_keeps _ _); intro v
  cases v.access with
  | alias os mutable subscripts temporary =>
    apply Keeps.bind _ (Keeps.get _); intro st
    apply Keeps.ite
    all_goals try (apply Keeps.bind _ (flowThrow_keeps _ _ _); intro)
    all_goals
      apply Keeps.bind _ _ (fun _ => Keeps.pure _ _)
      apply keeps_forIn; intro o _ _
      apply Keeps.bind _ (lookup_keeps _ _); intro w
      exact Keeps.bind _ (requireInit_keeps _ _ _) fun _ => Keeps.pure _ _
  | _ => exact Keeps.bind _ (requireInit_keeps _ _ _) fun _ => Keeps.pure _ _

theorem checkReplaced_keeps (p : Program) (x : Name) (q : Place) (v : VarState) (path : Path) :
    Keeps x (checkReplaced p q v path) := by
  rw [checkReplaced_steps]
  split
  · apply Keeps.bind _ (Keeps.bind _ (readPlace_keeps _ _ _) (fun _ => Keeps.pure _ _)); intro
    exact checkPartEnd_keeps _ _ _ _
  · exact Keeps.throw x (CheckError.immutablePlace q)

/-- A successful strict or conditional destruction leaves every other root
unchanged, in every checker phase. -/
theorem checkDrop_keeps (p : Program) (x : Name) (q : Place) (conditional : Bool) (target : Option Place)
    (other : (splitPlace q).1 ≠ x) :
    Keeps x (checkDrop p q conditional target) := by
  rw [checkDrop_steps]
  apply Keeps.bind _ (dropCall_keeps _ _ _); intro
  apply Keeps.bind _ (lookup_keeps _ _); intro v
  apply Keeps.bind _ (Keeps.get _); intro st
  apply Keeps.ite _ _ _ _ (Keeps.pure _ _)
  split
  · exact Keeps.bind _ (checkReplaced_keeps _ _ _ _ _) fun _ => Keeps.pure _ _
  apply Keeps.bind _ (placeTy_keeps _ _ _); intro ty
  apply Keeps.bind _ (noOwnOrigin_keeps _ _); intro bad
  apply Keeps.ite _ _ _ _ (Keeps.throwBind _ _ _)
  have tail : Keeps x (do checkPartEnd p v (splitPlace q).2; markMoved p q) :=
    Keeps.bind _ (checkPartEnd_keeps _ _ _ _) fun _ => markMoved_keeps _ _ _ other
  have mutable : Keeps x (if v.access.canChange then (do checkPartEnd p v (splitPlace q).2; markMoved p q)
      else (do throw (CheckError.transferFromBorrowed q); checkPartEnd p v (splitPlace q).2; markMoved p q)) :=
    Keeps.ite _ _ _ _ tail (Keeps.throwBind _ _ _)
  apply Keeps.ite _ _ _ _ mutable
  exact Keeps.bind _ (flowThrow_keeps _ _ _) fun _ => mutable

/-- The target that an assignment names changes no destruction of a place
that is no element: only an element it replaces ends in place. -/
theorem checkDrop_target_irrelevant (p : Program) (q : Place) (conditional : Bool)
    (target : Option Place) (idx : splitPlace.indexed q = false) :
    checkDrop p q conditional target = checkDrop p q conditional := by
  simp only [checkDrop_steps, idx, Bool.false_and, Bool.false_eq_true, ite_false]

/-- All the drops at an expression boundary preserve an unrelated root.
The alias replacement path can check the referents of a mutable reference. -/
theorem endDrops_keeps (prog : Program) (x : Name) (ps : List Place) (t : Ty) (target : Option Place)
    (other : ∀ p ∈ ps, (splitPlace p).1 ≠ x) : Keeps x (endDrops prog ps t target) := by
  unfold endDrops
  apply Keeps.bind _ _ (fun _ => Keeps.pure _ _)
  apply keeps_forIn; intro p mem replaced
  apply Keeps.bind _ (lookup_keeps _ _); intro v
  apply Keeps.ite
  · apply Keeps.ite _ _ _ _ _ (Keeps.throwBind _ _ _)
    apply Keeps.ite _ _ _ _ _ (Keeps.throwBind _ _ _)
    apply Keeps.bind _ (Keeps.bind _ (readPlace_keeps _ _ _) (fun _ => Keeps.pure _ _)); intro
    apply Keeps.bind _ (Keeps.get _); intro st
    apply Keeps.bind _ _ (fun _ => Keeps.bind _ (dropCall_keeps _ _ _) (fun _ => Keeps.pure _ _))
    apply keeps_forIn; intro q _ _
    cases splitPlace q with
    | mk y path =>
      apply Keeps.bind _ (lookup_keeps _ _); intro w
      exact Keeps.bind _ (checkPartEnd_keeps _ _ _ _) fun _ => Keeps.pure _ _
  · exact Keeps.bind _ (checkDrop_keeps _ _ _ _ _ (other p mem)) fun _ => Keeps.pure _ _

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

/-- The real expression-boundary checker preserves a live source variable
when its root is a single owned slot. This holds for every sublist or reordered
selection of the emitted targets, including the boundary of a deferred getter. -/
theorem sourceCleanup_keeps_root (ctx : Ctx) (x : Name) (ordinary : isTempName x = false)
    (canonical : ∀ q ∈ ctx.owned, (splitPlace q).1 = x → q = .var x)
    (acc : Temps) (top : Bool) (e : Expr) (source : e.sourceSyntax = true) (after : List Place)
    (live : after.contains (.var x) = true) (ps : List Place)
    (scheduled : ∀ q ∈ ps, q ∈ exprDrops (elabExpr ctx top (tempExpr ctx.prog ctx.env acc e).1 after).out)
    (t : Ty) (target : Option Place) : Keeps x (endDrops ctx.prog ps t target) := by
  apply endDrops_keeps
  intro q h root
  have away : Protected q ctx.owned after := by
    by_cases owned : q ∈ ctx.owned
    · rw [canonical q owned root]; exact .inr live
    · exact .inl owned
  have clear := tempExpr_keeps_slot ctx.prog ctx.env q (other_temp x ordinary q root) acc e
    (by simp [sourceExprSlots_empty e source])
  exact elabExpr_protects ctx q top _ after away clear (scheduled q h)

theorem stmt_drop (p : Program) (sig : FunDecl) (q : Place) (conditional : Bool) :
  checkStmt p sig (if conditional then .dropIfPresent q else .drop q) = checkDrop p q conditional := by
  cases conditional <;> rw [checkStmt]
  all_goals first | rfl | intro _ _ _ h; cases h | intro _ _ h; cases h

/-- The real block checker preserves other bindings when checking the
elaborator’s strict or conditional destruction statements. -/
theorem drops_map_keeps (p : Program) (sig : FunDecl) (x : Name) (ds : List Place)
    (conditional : Place → Bool) (ps : List Place)
    (due : ∀ q ∈ ps, ds.contains q = true) (away : ∀ q ∈ ps, (splitPlace q).1 ≠ x) :
    Keeps x (checkBlock p sig (ps.map fun q =>
      if conditional q then .dropIfPresent q else .drop q)) := by
  induction ps with
  | nil => simp only [List.map_nil, checkBlock_nil]; exact Keeps.pure _ _
  | cons q rest ih =>
    have tail := ih (fun a h => due a (List.mem_cons_of_mem _ h))
      (fun a h => away a (List.mem_cons_of_mem _ h))
    simp only [List.map_cons, checkBlock_cons, stmt_drop]
    apply Keeps.bind _ _ (fun _ => Keeps.bind _ (checkDrop_keeps _ _ _ _ _
      (away q List.mem_cons_self)) (fun _ => tail))
    intro s a t h; cases h; rfl

theorem drops_keeps (p : Program) (sig : FunDecl) (x : Name) (owned ds : List Place) (conditional : Place → Bool)
    (away : ∀ q ∈ owned, ds.contains q = true → (splitPlace q).1 ≠ x) :
    Keeps x (checkBlock p sig (drops owned ds conditional)) := by
  unfold drops
  apply drops_map_keeps
  · intro q hq
    exact (List.mem_filter.mp (mem_of_mem_outerOnly hq)).2
  · intro q hq
    exact away q (List.mem_filter.mp (mem_of_mem_outerOnly hq)).1
      (List.mem_filter.mp (mem_of_mem_outerOnly hq)).2

/-- The destructive preamble of an ordinary function leaves every root the
elaborator computes live on entry in its original state on success. -/
theorem entryDrops_keeps (prog : Program) (sig : FunDecl) (sl : Slots) (env : TyEnv) (ps : List Param) (body : List Stmt)
    (x : Name) : let params := (ownedParams ps).reverse; let owned := union params (declaredBlock body).reverse
    let entry := (elabBlockLive ⟨prog, sl, owned, env, params, false, []⟩ body sl.kept).1
    entry.contains (.var x) = true → Keeps x (checkBlock prog sig (drops owned (diff params entry))) := by
  intro params owned entry live
  apply drops_keeps
  intro q h due root
  have eq := (function_owned_roots ps body).canonical x q h root
  subst q
  haveI : LawfulBEq Place := {eq_of_beq := (Place.beq_iff _ _).mp, rfl := (Place.beq_iff _ _).mpr rfl}
  have keep : Place.var x ∈ entry := List.contains_iff_mem.mp live
  simp [diff, keep] at due

end MojoGrimoire.Check.ElaborationFrame
