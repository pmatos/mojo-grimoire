import MojoGrimoire.Soundness.FieldCall
import MojoGrimoire.Soundness.ScalarCall
import MojoGrimoire.Check.KeepFragments

/-!
A mutable parameter grants permission for its entire borrow, including
all the fields it can pass on. Nested calls return effects at the
argument paths. The block needs effects at its own parameter paths.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- A direct field chain is a plain expression. In particular it has
no contextual list literal to validate during assignment. -/
theorem FieldSource.plain {prog vars e v t} (source : FieldSource prog vars e v t) :
    Untouched.plainExpr e = true := by
  cases source with
  | place path => exact Untouched.placeRoot_plain _ _ (placeRoot_of_fieldSteps path)

/-- Every variable with mutable parameter access is bound to a path
the current body may write. Locals need no such permission. -/
def FieldPermissions (vars : List VarState) (env : Env) (allowed : List Ref) : Prop :=
  ∀ v ∈ vars, v.access = .mutable → ∀ b, env.lookup v.name = some b → b.ref ∈ allowed

variable {prog : Program} {fd : FunDecl} {m : Machine} {env : Env}
  {vars : List VarState} {allowed : List Ref}

/-- The parameter list and the actual bindings determine all permissions
at body entry, even though the variable records are in reverse order. -/
theorem ParamCellsAt.permissions {store}
    (cells : ParamCellsAt true prog fd.params store env)
    (frame : ScalarFrameAt true prog store (funStart prog fd .flow).vars env)
    (each : ∀ p ∈ fd.params, FieldParam prog p) :
    FieldPermissions (funStart prog fd .flow).vars env (parameterWrites fd.params env) := by
  intro v mem writable b lookup
  change v ∈ bodyStates fd at mem
  rw [bodyStates_of_no_out fd (fun p hp => (each p hp).noOut)] at mem
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp mem
  have hp := List.mem_reverse.mp hp
  obtain ⟨c, paired⟩ := exists_zip_of_mem_left cells.length.symm hp
  have name := (cells.cells _ _ paired).1
  rw [paramState_name, ← name, lookup_of_mem frame.envDistinct (List.of_mem_zip paired).2] at lookup
  cases Option.some.inj lookup
  rcases (each p hp).mode with read | change
  · rw [paramState_read read] at writable
    cases writable
  · exact List.mem_filterMap.mpr ⟨_, paired, by simp [change]⟩

/-- Changing only initialization information keeps all permissions. -/
theorem FieldPermissions.weaken {after} (permit : FieldPermissions vars env allowed)
    (less : ScalarWeaker vars after) : FieldPermissions after env allowed := by
  intro v mem writable b lookup
  obtain ⟨old, member, h⟩ := less.mem mem
  exact permit old member (h.access.symm.trans writable) b (h.name ▸ lookup)

/-- A statement that changes only the initialization information of
variables preserves the environment and its permissions for the rest
of the block. The tail may introduce locals or return early. -/
theorem execFieldStep {mid after stmt body res live} {n : Nat}
    (permit : FieldPermissions vars env allowed) (less : ScalarWeaker vars mid)
    (first : Executes (execStmt prog n false env stmt) m
      (ScopePostAt true allowed prog vars mid env m.store))
    (rest : ∀ s : Machine, ScalarFrameAt true prog s.store mid env → FieldPermissions mid env allowed →
      Executes (execBlock prog n false env body) s
        (fun result store => live = true ∧ ScopePostAt true allowed prog mid after env s.store result store)
        (ReturnPostAt allowed prog res env s.store)) :
    Executes (execBlock prog (n + 1) false env (stmt :: body)) m
      (fun result store => live = true ∧ ScopePostAt true allowed prog vars after env m.store result store)
      (ReturnPostAt allowed prog res env m.store) := by
  refine execBlock_cons (midLive := true) (first.noReturn.weaken fun _ _ done => ⟨rfl, done⟩) ?_
  intro inner state _ done
  obtain ⟨locals, eq, len⟩ := done.locals
  have count : mid.length = vars.length := by simpa using congrArg List.length less.names
  have nil : locals = [] := List.length_eq_zero_iff.mp (by omega)
  rw [nil, List.nil_append] at eq
  subst inner
  exact rest state done.frame (permit.weaken less)

/-- A checked mutable argument contributes only a path at or below
one of the caller's writable bindings. -/
theorem FieldPermissions.covers {store building} {args : List Expr} {params : List Param}
    (permit : FieldPermissions vars env allowed)
    (frame : ScalarFrameAt true prog store vars env building)
    (typed : ∀ a p, (a, p) ∈ args.zip params → p.conv = .mutable → CheckedFieldArg prog vars a p) :
    ∀ r ∈ fieldWrites env args params, ∃ base ∈ allowed, base.loc = r.loc ∧ base.path <+: r.path := by
  intro r mem
  obtain ⟨⟨a, p⟩, pair, atRef⟩ := List.mem_filterMap.mp mem
  by_cases writable : p.conv = .mutable
  case neg =>
    simp [guard, writable] at atRef
    cases atRef
  obtain ⟨_, v, source, change⟩ := typed a p pair writable
  cases source with
  | @place q v steps _ path found access source declared =>
    obtain ⟨base, _, bound, _, free, _⟩ := fieldBase frame found access source
    simp [guard, writable, path, bound, partBinding] at atRef
    subst r
    have can := change writable
    have mutableAccess := (access.resolve_left free).resolve_left (canChange_readOnly can)
    exact ⟨base, permit v (List.mem_of_find?_eq_some found) mutableAccess _ bound, rfl, List.prefix_append _ _⟩

/-- After a nested call statement the caller has the same variables.
Each field the call changed is covered by a mutable binding of this
body. The only hypothesis about the callee's execution concerns its
block at smaller fuel. -/
theorem checkedFieldCall {s out : Check.State} {callee : Name} {args : List Expr}
    {caller : FunDecl} {fuel : Nat}
    (accepted : checkProgram prog = .ok ()) (free : structFree prog callee = true)
    (found : findCallee prog callee = some fd) (origin : fd.origin = none)
    (fields : ∀ a ∈ args, ∃ v t, FieldSource prog s.vars a v t)
    (each : ∀ p ∈ fd.params, FieldParam prog p)
    (checked : (checkStmt prog caller (.expr (.call callee args))).run s = .ok ((), out))
    (frame : ScalarFrameAt true prog m.store s.vars env) (permit : FieldPermissions s.vars env allowed)
    (body : FieldBlock prog fd fuel) :
    out.vars = s.vars ∧ out.live = s.live ∧
    Executes (execStmt prog fuel false env (.expr (.call callee args))) m
      (ScopePostAt true allowed prog s.vars out.vars env m.store) := by
  have plain : Untouched.plainArgs args = true := by
    apply (Untouched.plainArgs_iff args).mpr
    intro a mem
    obtain ⟨_, _, source⟩ := fields _ mem
    exact source.plain
  obtain ⟨same, live, _, _, _, run⟩ := checkStmt_directCall plain checked
  have params := funSig_params_noOut (fd := fd) fun p mem => (each p mem).noOut
  have argsOk := checkedFieldArgs fields (params.symm ▸ each) (callSig_of_found free found) run
  rw [params] at argsOk
  have covered := permit.covers frame fun a p mem _ => argsOk.2.1 a p mem
  refine ⟨same, live, ?_⟩
  have discard : ∀ k < fuel, Executes (evalCall prog k env (.call callee args) [] [] [] true) m
      (fun r store => r = .value .none ∧ ScopePostAt true allowed prog s.vars s.vars env m.store env store) := by
    intro k lt
    have smaller : FieldBlock prog fd k := fun n hn => body n (Nat.lt_trans hn lt)
    refine (evalCall_fields true accepted free found origin run fields each frame smaller).weaken ?_
    rintro _ _ ⟨none, -, restored, effect⟩
    have writes : OverwritesAt allowed env m.store _ := (effect.within covered).mono (fun _ mem => (List.mem_filter.mp mem).1)
    exact ⟨none rfl, ScopePost.same restored rfl (Confined.ofOverwrites writes)⟩
  rw [same]
  refine (execDiscardedCall discard).weaken ?_
  rintro _ _ ⟨rfl, done⟩
  exact done

end MojoGrimoire.Soundness
