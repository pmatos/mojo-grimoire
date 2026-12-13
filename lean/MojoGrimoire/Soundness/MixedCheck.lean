import MojoGrimoire.Soundness.FieldReturn

/-!
Ordinary calls in a body with field permissions. A mutable argument
is a direct place checked for write permission. A read may forward
a struct, load a scalar or evaluate a whole expression. The latter
includes a nested call or construction. An owned scalar is copied.
-/

namespace MojoGrimoire.Soundness

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- Scalar and read-only struct parameters, plus mutable structs. -/
def MixedParam (prog : Program) (p : Param) : Prop :=
  RootParam prog p ∨ p.conv = .mutable ∧ ∃ S, p.ty = .struct S

/-- Every mixed parameter is suitable for the body frame. -/
theorem MixedParam.body {prog p} (param : MixedParam prog p) : BodyParam prog p := by
  rcases param with (scalar | struct) | ⟨writable, -⟩
  · obtain ⟨read | owned | writable, ty⟩ := scalarParam_parts scalar
    · exact .inl (.inr ⟨read, ty⟩)
    · exact .inr ⟨owned, ty⟩
    · exact .inl (.inl ⟨.inr ⟨rfl, writable⟩, passedByValue_mutable prog writable⟩)
  · obtain ⟨byRef, read⟩ := passedByValue_struct struct
    exact .inl (.inl ⟨.inl ⟨read, structParam_ty struct⟩, byRef⟩)
  · exact .inl (.inl ⟨.inr ⟨rfl, writable⟩, passedByValue_mutable prog writable⟩)

/-- The receiver of a mixed argument never expects an output. -/
theorem MixedParam.noOut {prog p} (param : MixedParam prog p) : p.conv ≠ .out :=
  param.body.noOut

/-- Every parameter takes a scalar or a struct, independent of mode. -/
theorem MixedParam.type {prog p} (param : MixedParam prog p) :
    scalarParam p = true ∨ ∃ S, p.ty = .struct S := by
  rcases param with root | ⟨-, ty⟩
  · exact root.imp_right structParam_ty
  · exact .inr ty

/-- Successful location and exclusivity checks, and provenance for
each mutable argument. Only the variable table has to agree with the
one at the call site. -/
structure MixedArguments (prog : Program) (vars : List VarState) (args : List Expr)
    (params : List Param) : Prop where
  writable : ∀ a p, (a, p) ∈ args.zip params → p.conv = .mutable → CheckedFieldArg prog vars a p
  exclusive : ∃ (s mid : Check.State), ∃ locs, s.vars = vars ∧
    (locationArgs prog params args).run s = .ok (locs, s) ∧
    (checkExclusive locs).run mid = .ok ((), mid)

/-- The expression induction uses the direct rule on field arguments
and descends into every other argument, including scalar copies. -/
def CallPolicy.mixed : CallPolicy :=
  ⟨MixedParam, CheckedFieldArg, MixedArguments⟩

/-- For an expression argument, the induction on validation supplies
its type when its argument check succeeds. Direct arguments instead
need only the declared paths. -/
def MixedInput (prog : Program) (s : Check.State) (callee : Name) (a : Expr) (p : Param) : Prop :=
  (FieldParam prog p ∧ ∃ v t, FieldSource prog s.vars a v t) ∨
    (p.conv ≠ .mutable ∧ ∀ fit, CheckReads (checkArg prog fit callee p .call a) s (fun l =>
      ScalarTypedIn .mixed prog (Strict s) s.vars a p.ty ∧ l.1 = ScalarCheck.scalarPlaces a))

/-- Obtain the ordinary expression rule from a successful call check,
using the shared induction over argument checks. The expression premises
concern only individual non-mutating parameter modes. -/
theorem checkedMixedCall {prog : Program} {s out : Check.State} {callee : Name} {args : List Expr}
    {asRef late arg : Bool} {target : Option Place} {fd : FunDecl} {t : Ty}
    (c : ScalarCalleeAt MixedParam prog callee fd)
    (unbound : s.vars.find? (·.name == callee) = none) (result : ValueTy fd.result)
    (bare : ∀ a ∈ args, ∀ inner pre early post, a ≠ .withDrops inner pre early post)
    (inputs : ∀ a p, (a, p) ∈ args.zip fd.params → MixedInput prog s callee a p)
    (checked : (checkExprAs prog asRef (.call callee args) late target arg).run s = .ok (t, out)) :
    ScalarTypedIn .mixed prog (Strict s) s.vars (.call callee args) fd.result := by
  obtain ⟨locs, fit, marks, mid, located, ok, exclusive⟩ :=
    checkExprAs_arguments (callSig_of_found c.free c.found) checked
  have same := funSig_params_noOut (fd := fd) fun p mem => (c.params p mem).noOut
  rw [same] at located ok
  let accept := fun a (p : Param) => CheckedFieldArg prog s.vars a p ∨
    (p.conv ≠ .mutable ∧ ScalarTypedIn .mixed prog (Strict s) s.vars a p.ty)
  have check := ScalarCheck.checkedPlaces (prog := prog) (s := s) accept
    fit callee .call fd.params.length args.length fd.params args bare
  have each : ∀ a p, (a, p) ∈ args.zip fd.params → CheckReads (checkArg prog fit callee p .call a) s
      (fun l => accept a p ∧ l.1 = ScalarCheck.scalarPlaces a) := by
    intro a p mem
    rcases inputs a p mem with ⟨param, _, _, source⟩ | ⟨copy, typed⟩
    · exact (checkFieldArg source param fit callee .call).weaken fun _ h => ⟨.inl h.1, h.2⟩
    · exact (typed fit).weaken fun _ h => ⟨.inr ⟨copy, h.1⟩, h.2⟩
  obtain ⟨-, arity, valid, -⟩ := check each s.changes marks mid ok
  exact .call c unbound result arity (fun a p mem no => ((valid a p mem).resolve_left no).2)
    ⟨fun a p mem writable => (valid a p mem).resolve_right (fun h => h.1 writable), s, mid, locs, rfl, located, exclusive⟩

end MojoGrimoire.Soundness
