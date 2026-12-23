import MojoGrimoireProofs.Soundness.FieldReturn
import MojoGrimoireProofs.Soundness.ScopedBody
import MojoGrimoireProofs.Soundness.ScalarParamState
import MojoGrimoireProofs.Soundness.ScalarCallValue
import MojoGrimoireProofs.Soundness.ScalarCall
import MojoGrimoireProofs.Check.KeepBlock
import MojoGrimoireProofs.Soundness.StructFragment
import MojoGrimoireProofs.Soundness.StructElab

/-!
A mutable parameter grants permission for its entire borrow, including
all the fields it can pass on. Nested calls return effects at the
argument paths. The block needs effects at its own parameter paths.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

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
    obtain ⟨base, _, bound, _, free, _⟩ := fieldBase frame found access source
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
