import MojoGrimoireProofs.Soundness.ScalarEval
import MojoGrimoireProofs.Soundness.ScalarCheckOperand
import MojoGrimoireProofs.Soundness.FieldPermissions
import MojoGrimoireProofs.Soundness.InitializerAssignCheck
import MojoGrimoireProofs.Soundness.InitializerParamCheck
import MojoGrimoireProofs.Soundness.StructEffect
import MojoGrimoireProofs.Soundness.ScalarControlEffect

/-!
Direct field assignments in a function with borrowed parameters.
Permission comes from checking the target. Evaluation of the right-hand
side can change the store, including the target, before the final write.
The block uses the same permissions for both steps.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

variable {prog : Program} {s out : Check.State} {fd : FunDecl} {m : Machine} {env : Env}
  {allowed : List Ref} {fuel : Nat} {v : VarState} {p : Place} {t : Ty}

/-- A field write can alter the record of touched paths. With the
starting variable complete, it preserves all the facts needed for
the resulting frame. -/
theorem fieldRecordsWeaker {vars : List VarState} {path : Path}
    (found : vars.find? (·.name == v.name) = some v) (full : v.uninit = []) :
    ScalarWeaker vars (setVar.go (receiverAssigned prog v path) vars) := by
  obtain ⟨before, after, next, old, updated, name, ty, access, ready, held⟩ :=
    directField_records (prog := prog) (path := path) found full
  rw [updated, old]
  clear old updated found
  induction before with
  | nil =>
    exact .cons ⟨name, ty, access, by rw [full, ready]; exact id, by simp [held]⟩ (.refl after)
  | cons u rest ih => exact .cons ⟨rfl, rfl, rfl, id, id⟩ ih

/-- A direct place remains a source at the same type after a change
to the initialization information of variables. -/
theorem FieldSource.weaken {a vars after} (h : FieldSource prog vars a v t)
    (less : ScalarWeaker vars after) : ∃ w, FieldSource prog after a w t := by
  cases h with
  | @place q v steps _ path found access source typed =>
    obtain ⟨w, seen, ty, same⟩ := less.aligned.find _ _ found
    have name := eq_of_beq (List.find?_some (p := fun u : VarState => u.name == v.name) seen)
    refine ⟨w, .place (steps := steps) (by rwa [name]) (by rwa [name]) (same ▸ access) ?_ ?_⟩
    · rwa [ty, same]
    · rwa [ty]

/-- A complete struct borrowed for writing admits assignment to any
declared field path. The right-hand side runs first and has to leave a
whole value of the field's type while respecting the same permissions. -/
theorem checkedFieldAssignment {e : Expr} {name : Name} {Q : Ty → Prop}
    (accepted : checkProgram prog = .ok ())
    (target : FieldSource prog s.vars (.place p) v t)
    (struct : v.ty = .struct name) (full : v.uninit = []) (field : ∀ x, p ≠ .var x)
    (origins : RefFacts.VarOrigins s.vars)
    (mode : checkExprAs prog false e false (some p) = checkExpr prog e)
    (noList : listUnknown e = false) (wrong : wrongIntLiteral e = none)
    (reads : CheckReads (checkExpr prog e) s Q)
    (checked : (checkSimple prog fd (.assign p e)).run s = .ok ((), out))
    (frame : ScalarFrameAt true prog m.store s.vars env) (permit : FieldPermissions s.vars env allowed)
    (value : Q t → ∀ n < fuel, Executes (evalExpr prog n env e) m (fun w store =>
      WholeValue prog t w ∧ OverwritesAt allowed env m.store store)) :
    ScalarWeaker s.vars out.vars ∧ out.live = s.live ∧
    Executes (execStmt prog fuel false env (.assign p e)) m
      (ScopePostAt true allowed prog s.vars out.vars env m.store) := by
  cases target with
  | @place p v steps _ path found access source typed =>
    obtain ⟨write, rhs, state⟩ := checkedDirectField found access.notAlias path field typed origins
      mode noList wrong reads checked
    have can := (ScalarCheck.requireMutableReads p .call s s.changes () s write).2 v
      (by rw [(splitPlace_fields path).1]; exact found)
    obtain ⟨base, w, bound, held, free, whole, root⟩ := fieldBase frame found access source
    have mutableAccess := (access.resolve_left free).resolve_left (canChange_readOnly can)
    have allowedBase := permit v (List.mem_of_find?_eq_some found) mutableAccess _ bound
    have named : ∃ b ∈ env, b.2.ref = base := ⟨_, lookup_mem bound, rfl⟩
    have lookup : env.lookup v.name = some ⟨base, false, .struct name, false⟩ := by
      rw [partBinding, mutableAccess, struct] at bound
      exact bound
    rw [struct] at whole root typed
    have root := root.resolve_right (by rintro ⟨_, scalar⟩; cases scalar)
    rw [fieldSteps_path path] at path
    have declared := fieldPath_of_typeOf p _ t path typed
    have assign := assignStructField (fuel := fuel) (m := m) (e := e)
      (Q := fun _ mid => OverwritesAt allowed env m.store mid)
      accepted frame.noDeinit lookup path declared (fun n lt =>
        (value rhs n lt).weaken fun _ _ ⟨val, changes⟩ =>
          ⟨changes, val, changes.root root, changes.whole held whole (fun _ _ => .inr accepted)⟩) false
    have less : ScalarWeaker s.vars out.vars := by
      rw [state]
      exact fieldRecordsWeaker found full
    refine ⟨less, by rw [state], assign.weaken ?_⟩
    rintro _ store ⟨rfl, _, mid, effect, update⟩
    obtain ⟨_, now, before⟩ := effect.whole held whole (fun _ _ => .inr accepted)
    have last := update.overwrites (effect.root root) now before named (List.mem_singleton_self _)
    have writes := effect.trans (last.within (by
      intro r mem
      obtain rfl := List.mem_singleton.mp mem
      exact ⟨base, allowedBase, rfl, List.prefix_append _ _⟩))
    exact ScopePost.same ((frame.overwrite writes (.inr accepted)).weaken less) less.names
      (Confined.ofOverwrites writes)

/-- The permission set and smaller fuel bound for expressions within
a body whose mutable parameters may point into struct cells. -/
def EvalContext.borrowed (accepted : checkProgram prog = .ok ()) (allowed : List Ref) (fuel : Nat) :
    EvalContext prog :=
  ⟨true, allowed, (· ≤ fuel), fun prior le => Nat.le_trans le prior, fun _ => accepted⟩

/-- A scalar assignment uses the expression induction at each smaller
fuel. Its right-hand side may itself write permitted fields, including
the target, before the final assignment. -/
theorem checkedTypedFieldAssignment {e : Expr} {name : Name} {P : List (Name × Ty)}
    (accepted : checkProgram prog = .ok ())
    (target : FieldSource prog s.vars (.place p) v t)
    (struct : v.ty = .struct name) (full : v.uninit = []) (field : ∀ x, p ≠ .var x)
    (scalar : t = .int ∨ t = .bool)
    (origins : RefFacts.VarOrigins s.vars) (expr : opExpr prog P e = true)
    (reads : CheckReads (checkExpr prog e) s (ScalarTypedAs prog (Strict s) s.vars e))
    (strict : Strict s)
    (checked : (checkSimple prog fd (.assign p e)).run s = .ok ((), out))
    (frame : ScalarFrameAt true prog m.store s.vars env) (permit : FieldPermissions s.vars env allowed)
    (steps : CallSteps prog (.borrowed accepted allowed fuel) s.vars env e) :
    ScalarWeaker s.vars out.vars ∧ out.live = s.live ∧
    Executes (execStmt prog fuel false env (.assign p e)) m
      (ScopePostAt true allowed prog s.vars out.vars env m.store) := by
  have plain := Untouched.opExpr_plain _ _ _ expr
  refine checkedFieldAssignment accepted target struct full field origins
    (by rw [checkExpr_asValue]; exact ScalarCheck.scalarExprModes (opArg_of_expr expr) false false _ false)
    (Untouched.plainExpr_listUnknown plain) (Untouched.plainExpr_wrongIntLiteral plain)
    reads checked frame permit ?_
  intro typed n lt
  have ty : ValueTy t := by rcases scalar with h | h <;> simp [ValueTy, h]
  have run := (evalTypedAt (typed.strict strict) steps).1 ty n m (Nat.le_of_lt lt) frame
  exact run.value.weaken fun _ _ ⟨val, writes⟩ => ⟨.scalar (val.scalar scalar), writes⟩

/-- Reading a scalar variable or a scalar field of a borrowed struct
checks and evaluates at the declared type without changing any cell. -/
theorem FieldSource.scalarRead {q : Place}
    (source : FieldSource prog s.vars (.place q) v t) (scalar : t = .int ∨ t = .bool)
    (frame : ScalarFrameAt true prog m.store s.vars env) :
    CheckReads (checkExpr prog (.place q)) s (· = t) ∧
    ∀ n, Executes (evalExpr prog n env (.place q)) m
      (fun w store => WholeValue prog t w ∧ store = m.store) := by
  cases source with
  | @place q v steps _ path found access source typed =>
    have reads : CheckReads (checkExpr prog (.place q)) s (· = t) := by
      rw [checkExpr_asValue, checkExprAs_place, usePlace_false]
      exact CheckReads.bind (checkIndicesFields prog s path) fun _ _ =>
        copyPlaceFields found access.notAlias path typed scalar
    refine ⟨reads, fun n => ?_⟩
    obtain ⟨base, _, bound, held, _, whole, _⟩ := fieldBase frame found access source
    obtain ⟨_, part, full⟩ := whole.get (fieldPath_of_typeOf q _ _ path typed)
    obtain ⟨_, type, read⟩ := fieldValue (prog := prog) (m := m) bound held path part (full.toScalar scalar) n
    exact read.executes.weaken (by
      rintro _ _ ⟨rfl, rfl⟩
      exact ⟨.scalar type, rfl⟩)

/-- A scalar read through a borrowed part supplies the right-hand
side of an assignment. The declared types must agree even if the two
places name the same cell. -/
theorem checkedFieldCopy {name : Name} {q : Place} {u : Ty} {sourceVar : VarState}
    (accepted : checkProgram prog = .ok ())
    (target : FieldSource prog s.vars (.place p) v t)
    (struct : v.ty = .struct name) (full : v.uninit = []) (field : ∀ x, p ≠ .var x)
    (origins : RefFacts.VarOrigins s.vars)
    (source : FieldSource prog s.vars (.place q) sourceVar u) (scalar : u = .int ∨ u = .bool)
    (checked : (checkSimple prog fd (.assign p (.place q))).run s = .ok ((), out))
    (frame : ScalarFrameAt true prog m.store s.vars env) (permit : FieldPermissions s.vars env allowed) :
    ScalarWeaker s.vars out.vars ∧ out.live = s.live ∧
    Executes (execStmt prog fuel false env (.assign p (.place q))) m
      (ScopePostAt true allowed prog s.vars out.vars env m.store) := by
  obtain ⟨reads, eval⟩ := source.scalarRead scalar frame
  refine checkedFieldAssignment accepted target struct full field origins
    (by rw [checkExpr_asValue, checkExprAs_place, checkExprAs_place])
    (Untouched.plainExpr_listUnknown source.plain) (Untouched.plainExpr_wrongIntLiteral source.plain)
    reads checked frame permit ?_
  rintro rfl n _
  refine (eval n).weaken ?_
  rintro _ _ ⟨val, rfl⟩
  exact ⟨val, OverwritesAt.refl _ _⟩

/-- Assigning a mutable scalar parameter. A parameter naming a field
of a larger cell writes at that exact path. A parameter naming an
ordinary scalar cell uses the same assignment rule. -/
theorem checkedScalarParam {prm : Param} {e : Expr} {Q : Ty → Prop}
    (accepted : checkProgram prog = .ok ())
    (found : s.vars.find? (·.name == prm.name) = some (paramState prm))
    (change : prm.conv = .mutable) (scalar : prm.ty = .int ∨ prm.ty = .bool)
    (origins : RefFacts.VarOrigins s.vars)
    (mode : checkExprAs prog false e false (some (.var prm.name)) = checkExpr prog e)
    (noList : listUnknown e = false) (wrong : wrongIntLiteral e = none)
    (reads : CheckReads (checkExpr prog e) s Q)
    (checked : (checkSimple prog fd (.assign (.var prm.name) e)).run s = .ok ((), out))
    (frame : ScalarFrameAt true prog m.store s.vars env) (permit : FieldPermissions s.vars env allowed)
    (value : Q prm.ty → ∀ n < fuel, Executes (evalExpr prog n env e) m (fun w store =>
      WholeValue prog prm.ty w ∧ OverwritesAt allowed env m.store store)) :
    out.vars = s.vars ∧ out.live = s.live ∧
    Executes (execStmt prog fuel false env (.assign (.var prm.name) e)) m
      (ScopePostAt true allowed prog s.vars out.vars env m.store) := by
  obtain ⟨rhs, state⟩ := checkedParamAssignment found change origins mode noList wrong reads checked
  have access := paramState_mutable change
  have seen : s.vars.find? (·.name == (paramState prm).name) = some (paramState prm) :=
    by rw [paramState_name]; exact found
  obtain ⟨r, _, lookup, held, _, whole, root⟩ := fieldBase frame seen (.inr (.inr access))
    (.inr ⟨by rw [access]; simp, by rw [paramState_ty]; exact scalar⟩)
  have permission := permit _ (List.mem_of_find?_eq_some seen) access _ lookup
  have named : ∃ b ∈ env, b.2.ref.loc = r.loc := ⟨_, lookup_mem lookup, rfl⟩
  rw [paramState_ty] at whole root
  rw [paramState_name, partBinding, access, paramState_ty] at lookup
  refine ⟨by rw [state], by rw [state], ?_⟩
  rw [state]
  refine (assignWholePart (base := r) (steps := []) (ty := prm.ty) (t := prm.ty)
    (Q := OverwritesAt allowed env m.store) frame.noDeinit lookup rfl ?_ false).weaken ?_
  · intro n lt
    refine (value rhs n lt).weaken ?_
    rintro w mid ⟨val, effect⟩
    obtain ⟨old, now, full⟩ := effect.whole held whole (fun _ _ => .inr accepted)
    simp only [List.append_nil]
    refine ⟨⟨old, now, full⟩, ?_⟩
    obtain ⟨cell, slot, read⟩ := Option.bind_eq_some_iff.mp now
    obtain ⟨next, set⟩ := set_of_get w.narrow r.path read (by rintro rfl; cases full.initialized)
    intro output depth k
    rw [writeRun slot set]
    refine ⟨rfl, effect.trans ?_⟩
    rcases root with struct | ⟨path, _⟩
    · obtain ⟨name, fs, atRoot⟩ := effect.root struct
      cases slot.symm.trans atRoot
      exact full.overwritePart val.narrow slot read set named permission
    · rw [path] at read set
      cases read
      cases set
      exact (Overwrites.setCell named slot (full.toScalar scalar) (val.narrow.toScalar scalar)).within (by simp)
  · rintro _ _ ⟨rfl, effect⟩
    exact ScopePost.same (frame.overwrite effect (.inr accepted)) rfl (Confined.ofOverwrites effect)

end MojoGrimoire.Soundness
