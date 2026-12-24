import MojoGrimoireProofs.Soundness.FieldCall
import MojoGrimoireProofs.Soundness.ScalarCall
import MojoGrimoireProofs.Check.KeepFragments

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
theorem FieldPermissions.covers {store} {args : List Expr} {params : List Param}
    (permit : FieldPermissions vars env allowed)
    (frame : ScalarFrameAt true prog store vars env)
    (typed : ∀ a p, (a, p) ∈ args.zip params → CheckedFieldArg prog vars a p) :
    ∀ r ∈ fieldWrites env args params, ∃ base ∈ allowed, base.loc = r.loc ∧ base.path <+: r.path := by
  intro r mem
  obtain ⟨⟨a, p⟩, pair, atRef⟩ := List.mem_filterMap.mp mem
  obtain ⟨_, v, source, change⟩ := typed a p pair
  cases source with
  | @place q v steps _ path found access source declared =>
    obtain ⟨base, _, ⟨_, bound⟩, _, free, _⟩ := fieldBase frame found access source
    by_cases writable : p.conv = .mutable
    case neg =>
      simp [guard, writable] at atRef
      cases atRef
    simp [guard, writable, path, bound, partBinding] at atRef
    subst r
    have can := change writable
    have mutableAccess := (access.resolve_left free).resolve_left (canChange_readOnly can)
    exact ⟨base, permit v (List.mem_of_find?_eq_some found) mutableAccess _ bound, rfl, List.prefix_append _ _⟩

end MojoGrimoire.Soundness
