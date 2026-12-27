import MojoGrimoireProofs.Check.FieldPassing
import MojoGrimoireProofs.Soundness.StructArgCheck
import MojoGrimoireProofs.Soundness.StructEval
import MojoGrimoireProofs.Soundness.ScalarBind

/-!
Field arguments in one call. The checker compares paths relative to
the variables in scope. The callee sees paths in store cells, which
may already have a prefix when the caller forwards a borrowed part.
For different caller variables the frame and write permissions matter.
For the same variable the common prefix cancels.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- A direct argument that arrives as a place. Its path extends the
binding of the variable it starts from. A mutable argument requires
permission to change that variable. -/
inductive FieldOrigin (prog : Program) (vars : List VarState) (env : Env) :
    Expr × Param → Ref → Prop where
  | direct {p : Place} {prm : Param} {v : VarState} {base : Ref} {steps : List Step}
      (path : fieldSteps p = some (v.name, steps)) (whole : caseHolder? p = none)
      (found : vars.find? (·.name == v.name) = some v) (access : ScalarAccess v.access)
      (lookup : env.lookup v.name = some (partBinding base v))
      (bound : (v.name, partBinding base v) ∈ named env)
      (mode : prm.conv = .read ∨ prm.conv = .mutable) (borrow : passedByValue prog prm = false)
      (view : isView prm.ty = false) (noPtr : holdsPointer prm.ty = false)
      (change : prm.conv = .mutable → v.access.canChange = true) :
      FieldOrigin prog vars env (.place p, prm) ⟨base.loc, base.path ++ steps⟩

/-- A direct field chain never picks out a bit of an integer. -/
theorem intElemBool_fields (prog : Program) {x p steps} (path : fieldSteps p = some (x, steps)) :
    intElemBool prog p = pure false := by
  cases p with
  | var => exact intElemBool_var _ _
  | field => exact intElemBool_field _ _ _
  | _ => simp [fieldSteps] at path

/-- A direct borrow of a variable or a field chain has one location,
with exactly the fields of the path in order. -/
theorem locationArgs_fields {prog : Program} {s : Check.State} {prm : Param}
    {v : VarState} {p : Place} {steps : List Step}
    (path : fieldSteps p = some (v.name, steps))
    (found : s.vars.find? (·.name == v.name) = some v) (access : ScalarAccess v.access)
    (borrow : passedByValue prog prm = false)
    (view : isView prm.ty = false) (own : (prm.name == joinedParam) = false) (noPtr : holdsPointer prm.ty = false) :
    (locationArgs prog [prm] [.place p]).run s =
      .ok ([{ conv := prm.conv, place := p, places := [p],
              shapes := [some (v.name, (splitPlace p).2.map ShapeStep.field)], param := prm.name }], s) := by
  have int := intElemBool_fields prog path
  have direct := resolvePlace_local (p := p) (v := v) (vars := s.vars)
    (by rw [(splitPlace_fields path).1]; exact found) access.notAlias
  have through := throughPart_local (p := p) (v := v) (vars := s.vars)
    (by rw [(splitPlace_fields path).1]; exact found) access.notAlias
  have shape : placeShape prog p = pure (some (v.name, (splitPlace p).2.map ShapeStep.field)) := by
    rw [placeShape_eq, (shapeOf_fields prog path).1, pure_bind]
    rfl
  exact locationArgs_direct borrow view own noPtr direct through (by rw [int]; rfl) (by rw [shape]; rfl)

/-- A prefix of field steps remains a prefix of the corresponding shapes. -/
theorem fieldShapePrefix {xs ys : Path} (pre : xs.map Step.field <+: ys.map Step.field) :
    (xs.map ShapeStep.field).isPrefixOf (ys.map ShapeStep.field) = true := by
  obtain ⟨suffix, rfl⟩ := (List.prefix_map_iff_of_injective (fun _ _ => Step.field.inj)).mp pre
  clear pre
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change ((x == x) && (xs.map ShapeStep.field).isPrefixOf ((xs ++ suffix).map ShapeStep.field)) = true
    simp only [beq_self_eq_true, Bool.true_and, ih]

/-- Overlap between two absolute paths entails overlap between their
bases. When both extend one base, the relative field shapes overlap. -/
theorem fieldOverlap {u v : Ref} {xs ys : Path}
    (over : Overlaps ⟨u.loc, u.path ++ xs.map Step.field⟩ ⟨v.loc, v.path ++ ys.map Step.field⟩) :
    Overlaps u v ∧ (u = v →
      (xs.map ShapeStep.field).isPrefixOf (ys.map ShapeStep.field) = true ∨
      (ys.map ShapeStep.field).isPrefixOf (xs.map ShapeStep.field) = true) := by
  constructor
  · refine ⟨over.1, ?_⟩
    rcases over.2 with pre | pre
    · exact List.prefix_or_prefix_of_prefix ((List.prefix_append _ _).trans pre) (List.prefix_append _ _)
    · exact List.prefix_or_prefix_of_prefix (List.prefix_append _ _) ((List.prefix_append _ _).trans pre)
  · rintro rfl
    exact over.2.imp (fun h => fieldShapePrefix ((List.prefix_append_right_inj _).mp h))
      (fun h => fieldShapePrefix ((List.prefix_append_right_inj _).mp h))

variable {prog : Program} {s mid checked out : Check.State} {env : Env}
  {params : List Param} {args : List Expr} {locs : List PassedLoc}

/-- A loaded argument has a source expression at the same position.
The two zips retain the position even when expressions repeat. -/
theorem argumentAt {actual : List Arg} {q : Param} {t : Arg}
    (arity : args.length = params.length) (mem : (q, t) ∈ params.zip actual) :
    ∃ b, (b, q) ∈ args.zip params ∧ ((b, q), t) ∈ (args.zip params).zip actual := by
  obtain ⟨i, lt, eq⟩ := List.mem_iff_getElem.mp mem
  have triple : i < ((args.zip params).zip actual).length := by
    simp only [List.length_zip] at lt ⊢
    omega
  have pair := List.getElem_mem triple
  simp only [List.getElem_zip, Prod.mk.injEq] at eq pair
  obtain ⟨rfl, rfl⟩ := eq
  exact ⟨_, (List.of_mem_zip pair).1, pair⟩

end MojoGrimoire.Soundness
