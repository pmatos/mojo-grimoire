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

theorem placeTy_keeps (p : Program) (x : Name) (a : Place) : Keeps x (placeTy p a) := by
  match a with
  | .var y => exact Keeps.bind _ (lookup_keeps x y) fun _ => Keeps.pure _ _
  | .field a f => exact Keeps.bind _ (placeTy_keeps p x a) fun _ => Keeps.lift _ _
  | .index a _ => exact Keeps.bind _ (placeTy_keeps p x a) fun _ => Keeps.lift _ _
  | .transferred a => exact placeTy_keeps p x a
termination_by structural a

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
