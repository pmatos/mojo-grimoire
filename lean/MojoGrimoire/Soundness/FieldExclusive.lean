import MojoGrimoire.Check.FieldPassing
import MojoGrimoire.Soundness.StructArgCheck
import MojoGrimoire.Soundness.StructEval
import MojoGrimoire.Soundness.ScalarBind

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
      (path : fieldSteps p = some (v.name, steps))
      (found : vars.find? (·.name == v.name) = some v) (access : ScalarAccess v.access)
      (lookup : env.lookup v.name = some (partBinding base v))
      (mode : prm.conv = .read ∨ prm.conv = .mutable) (borrow : passedByValue prog prm = false)
      (change : prm.conv = .mutable → v.access.canChange = true) :
      FieldOrigin prog vars env (.place p, prm) ⟨base.loc, base.path ++ steps⟩

/-- A direct field chain never indexes an integer. -/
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
    (mode : prm.conv = .read ∨ prm.conv = .mutable) (borrow : passedByValue prog prm = false) :
    (locationArgs prog [prm] [.place p]).run s =
      .ok ([{ conv := prm.conv, place := p, places := [p],
              shapes := [some (v.name, (splitPlace p).2.map ShapeStep.field)] }], s) := by
  have int := intElemBool_fields prog path
  have direct := resolvePlace_local (p := p) (v := v) (vars := s.vars)
    (by rw [(splitPlace_fields path).1]; exact found) access.notAlias
  have shape : placeShape prog p = pure (some (v.name, (splitPlace p).2.map ShapeStep.field)) := by
    rw [placeShape_eq, (shapeOf_fields prog path).1, pure_bind]
    rfl
  exact locationArgs_direct mode borrow direct (by rw [int]; rfl) (by rw [shape]; rfl)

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

/-- Two arguments of a checked call whose run-time references overlap
must both be reads. The other arguments can include copied values. -/
theorem fieldArgumentsApart
    (located : (locationArgs prog params args).run s = .ok (locs, mid))
    (exclusive : (checkExclusive locs).run checked = .ok ((), out)) (frame : CellsApart s.vars env) :
    (args.zip params).Pairwise fun a b => ∀ r t,
      FieldOrigin prog s.vars env a r → FieldOrigin prog s.vars env b t → Overlaps r t →
      a.2.conv = .read ∧ b.2.conv = .read := by
  apply List.pairwise_of_forall_sublist
  intro a b sub r t first second over
  cases first with
  | @direct p prm v base steps path found access lookup mode borrow change =>
    cases second with
    | @direct q other w root more path' found' access' lookup' mode' borrow' change' =>
      rw [fieldSteps_path path, fieldSteps_path path'] at over
      have ⟨roots, relative⟩ := fieldOverlap (u := base) (v := root) over
      by_cases same : v.name = w.name
      · rw [← same] at found'
        cases Option.some.inj (found.symm.trans found')
        have eq : base = root := congrArg Binding.ref (Option.some.inj (lookup.symm.trans lookup'))
        exact directArguments_read located exclusive sub mode mode'
          (locationArgs_fields path found access mode borrow)
          (locationArgs_fields path' found access' mode' borrow') (relative eq)
      · have ro := frame _ (List.mem_of_find?_eq_some found) _ (List.mem_of_find?_eq_some found')
          same _ _ lookup lookup' rfl rfl roots
        exact ⟨mode.resolve_right fun m => canChange_readOnly (change m) ro.1,
          mode'.resolve_right fun m => canChange_readOnly (change' m) ro.2⟩

/-- A loaded argument has a source expression at the same position.
The two zips retain the position even when expressions repeat. -/
theorem argumentAt {α : Type} {actual : List α} {q : Param} {t : α}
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

/-- Translate exclusivity into the premise of parameter binding. A copied
value or temporary contributes no place. Matching by position keeps two
occurrences of the same expression distinct. -/
theorem PlacesApart.ofChecked {actual : List Arg}
    (located : (locationArgs prog params args).run s = .ok (locs, mid))
    (exclusive : (checkExclusive locs).run checked = .ok ((), out)) (frame : CellsApart s.vars env)
    (arity : args.length = params.length)
    (origins : ∀ a p r, ((a, p), .place r) ∈ (args.zip params).zip actual →
      FieldOrigin prog s.vars env (a, p) r) :
    PlacesApart params actual := by
  have apart := fieldArgumentsApart located exclusive frame
  clear located exclusive
  induction params generalizing args actual with
  | nil => cases actual <;> trivial
  | cons p params ih =>
    cases args with
    | nil => simp at arity
    | cons a args =>
      cases actual with
      | nil => trivial
      | cons x actual =>
        rw [List.zip_cons_cons, List.pairwise_cons] at apart
        have tail := ih (args := args) (actual := actual) (by simpa using arity)
          (fun b q t h => origins b q t (.tail _ h)) apart.2
        cases x with
        | value | temp | tempBack => exact tail
        | place r =>
          refine ⟨?_, tail⟩
          intro q t mem over
          obtain ⟨b, pair, atArg⟩ := argumentAt (by simpa using arity : args.length = params.length) mem
          exact apart.1 _ pair _ _ (origins a p r (.head _)) (origins b q t (.tail _ atArg)) over

/-- A parameter can receive a fresh scalar copy, borrow a read-only
struct temporary or borrow a place from the caller. Only a direct
borrow can supply a mutable parameter. It retains its exact source,
type and reference in the caller's store. -/
structure FieldBindings (prog : Program) (vars : List VarState) (env : Env) (base : Array Value)
    (args : List Expr) (params : List Param) (inner : Env) (store : Array Value)
    (temps : List Nat := []) : Prop where
  cells : ParamCellsAt true prog params store inner
  grown : Overwrites [] base store
  sources : ∀ q b, (q, b) ∈ params.zip inner →
    (q.conv ≠ .mutable ∧ (base.size ≤ b.2.ref.loc ∨
      b.2.ref.loc ∈ temps ∧ StructRoot base b.2.ref)) ∨
    (∃ a, (a, q) ∈ args.zip params ∧ FieldOrigin prog vars env (a, q) b.2.ref ∧
      ArgAt prog env base q (.place b.2.ref) true)

/-- A list with no temporary cells has none to copy back. -/
theorem noBack_of_noTemps {actual : List Arg} (none : tempLocs actual = []) :
    ∀ a ∈ actual, ∀ b r, a ≠ .tempBack b r := by
  rintro a mem b r rfl
  obtain ⟨before, after, eq⟩ := List.append_of_mem mem
  rw [eq] at none
  clear mem eq
  induction before with
  | nil => cases none
  | cons h _ ih => cases h <;> simp [tempLocs] at none <;> exact ih none

/-- Bind in the store left by the last argument. Exclusivity is
established at the positions of actual places. A struct temporary
borrows its fresh cell and cannot grant write permission. -/
theorem bindFields {vars : List VarState} {m : Machine} {actual : List Arg} (n : Nat)
    (noOut : ∀ p ∈ params, p.conv ≠ .out)
    (arity : args.length = params.length) (apart : PlacesApart params actual)
    (len : actual.length = params.length)
    (typed : ∀ q x, (q, x) ∈ params.zip actual → ArgAt prog env m.store q x true)
    (origins : ∀ a q r, ((a, q), .place r) ∈ (args.zip params).zip actual →
      FieldOrigin prog vars env (a, q) r)
    (copy : ∀ q v, (q, .value v) ∈ params.zip actual → q.conv ≠ .mutable)
    (distinct : (tempLocs actual).Nodup)
    (outside : ∀ l ∈ tempLocs actual, ∀ b ∈ env, b.2.ref.loc ≠ l)
    (noBack : ∀ x ∈ actual, ∀ b r, x ≠ .tempBack b r) :
    Executes (bindParams prog n params actual) m
      (fun inner store => FieldBindings prog vars env m.store args params inner store (tempLocs actual)) := by
  refine (bindParams_scalar n m noOut len typed apart distinct outside).weaken ?_
  rintro inner last ⟨cells, grown, bound, -⟩
  refine ⟨cells, grown, ?_⟩
  intro q b mem
  rcases bound q b mem with ⟨fresh, v, passed⟩ | ⟨temp, _, arg | ⟨u, arg⟩⟩ | ⟨place, -⟩
  · exact .inl ⟨copy q v passed, .inl fresh⟩
  · obtain ⟨read, _, ⟨S, ty⟩, w, slot, whole⟩ := typed _ _ arg
    rw [ty] at whole
    obtain ⟨name, fs, rfl⟩ := whole.structShape
    exact .inl ⟨by simp [read], .inr ⟨temp, name, fs, slot⟩⟩
  · exact absurd rfl (noBack _ (List.of_mem_zip arg).2 u _)
  · obtain ⟨a, pair, atArg⟩ := argumentAt arity place
    exact .inr ⟨a, pair, origins _ _ _ atArg, typed _ _ place⟩

end MojoGrimoire.Soundness
