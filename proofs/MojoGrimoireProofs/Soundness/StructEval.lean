import MojoGrimoireProofs.Soundness.InitializerCall
import MojoGrimoireProofs.Soundness.StructConstruct
import MojoGrimoireProofs.Soundness.StructGrammar

/-!
The runs of the two forms of expression that the struct fragment adds. A
field read of a `read` or `mut` struct parameter starts at its binding,
which names a whole struct at a root or a field. Evaluation gives a
scalar value, a result or a location for a later read. For a receiver under construction it suffices that
the path itself holds a whole value. A construction evaluates its arguments, each a
scalar expression or a construction of its field's type, and builds a
whole value of its struct.
-/

namespace MojoGrimoire.Soundness

variable {building : Bool}
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- Runtime field steps and validation name the same path. -/
theorem fieldSteps_path : ∀ {p : Place} {x : Name} {steps : List Step},
    fieldSteps p = some (x, steps) → steps = (splitPlace p).2.map Step.field
  | .var y, _, _, h => by
    simp only [fieldSteps, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.2, Check.splitPlace_var]
    rfl
  | .field q f, _, _, h => by
    have named := fieldSteps_named h
    replace h := fieldSteps_field h
    obtain ⟨⟨y, inner⟩, hq, eq⟩ := h
    simp only [Prod.mk.injEq] at eq
    rw [← eq.2, fieldSteps_path hq, Check.splitPlace_field]
    simp [(splitPlace_fields hq).2]
  | .index .., _, _, h | .transferred _, _, _, h => by simp [fieldSteps] at h

/-- A scalar field of a borrowed parameter or an initialized part
of the receiver gives a value, a location and a result of its type. -/
theorem fieldRuns {prog : Program} {ctx : EvalContext prog} {vars : List VarState} {env : Env} {p : Place} {x : Name}
    {v : VarState} {u : Ty} (found : vars.find? (·.name == x) = some v) (root : placeRoot p = some x)
    (param : ((v.access = .readOnly ∨ v.access = .mutable) ∨
        v.access = .constructing ∧ initialized v.uninit (splitPlace p).2 = true) ∧
      ∃ S, v.ty = .struct S) (typed : pathTy prog v.ty p = some u) (scalar : u = .int ∨ u = .bool) :
    ScalarRunsAt prog ctx vars env (.place p) u := by
  intro building fuel m calls frame
  have name : v.name = x := eq_of_beq (List.find?_some (p := fun v : VarState => v.name == x) found)
  obtain ⟨steps, path⟩ := fieldSteps_of_root root typed
  have fieldPath := fieldPath_of_typeOf p steps u path typed
  have read : ∃ (b : Binding) (w : Value), env.lookup v.name = some b ∧ b.ty = v.ty ∧ partAt m.store b.ref = some w ∧
      ∃ part, w.part steps = some part ∧ WholeValue prog u part := by
    rcases param.1 with access | ⟨out, filled⟩
    · obtain ⟨r, w, ⟨_, lookup⟩, held, cell⟩ := frame.lookupAny (List.mem_of_find?_eq_some found) (.inr access)
      rcases cell with ⟨-, cell⟩ | ⟨cell, -⟩
      · obtain ⟨S, hS⟩ := param.2
        have ty := cell.ty
        rw [hS] at ty
        rcases ty with (h | h) | ⟨_, h, -⟩ <;> cases h
      · exact ⟨_, w, lookup, rfl, held, cell.whole.part fieldPath⟩
    · obtain ⟨b, lookup, extra⟩ := frame.refBindings v (List.mem_of_find?_eq_some found) (by simp [ScalarAccess, out])
      cases building with
      | false =>
        obtain ⟨⟨_, _, _, _, alias⟩, -⟩ := extra
        rw [out] at alias
        cases alias
      | true =>
        obtain ⟨-, ⟨-, type⟩, atRoot, w, slot, -, ready⟩ := extra
        rw [fieldSteps_path path] at fieldPath ⊢
        exact ⟨b, w, lookup, type, by simp [partAt, atRoot, slot, Value.part], ready fieldPath filled⟩
  obtain ⟨b, w, lookup, type, held, w', part, hw'⟩ := read
  rw [← type] at fieldPath
  rw [name] at lookup
  have sw := hw'.toScalar scalar
  have value (k : Nat) : Gives (evalExpr prog k env (.place p)) m (ValueOf u) := by
    obtain ⟨r, hr, read⟩ := fieldValue (prog := prog) lookup held fieldPath path part sw k
    exact ⟨r, hr.valueOf, read⟩
  refine ⟨(value fuel).exec, ?_, ?_⟩
  · cases fuel with
    | zero => exact Executes.out _ _
    | succ n =>
      have locate := fieldsResult (prog := prog) lookup m p steps n fieldPath path
      have operand : ReadOnly (evalOperand prog (n + 1) env (.place p)) m
          (.loc {b.ref with path := b.ref.path ++ steps}) := by
        rw [evalOperand_place]
        exact (locate.bind (ReadOnly.pure (Operand.loc _) m)).nested 1
      refine (Gives.exec (q := OperandAt m.store u) ⟨_, ?_, operand⟩).weaken
        fun _ _ ⟨h, grown⟩ => ⟨h.overwrite grown, grown⟩
      obtain ⟨cell, slot, inner⟩ := Option.bind_eq_some_iff.mp held
      exact .loc slot (by simp [Value.part_append, inner, part]) sw
  · cases fuel with
    | zero => exact Executes.out _ _
    | succ n =>
      rw [evalResult_place]
      exact Gives.exec (((value n).bind fun v h => Gives.pure (post := Returns _) m ⟨v, rfl, h⟩).nested 1)

/-- What a construction's argument is, once evaluated, at the type of its
field: an operand of a scalar type, or the value of a struct type. -/
def FieldOperand (prog : Program) (t : Ty) (o : Operand) (store : Array Value) : Prop :=
  ((t = .int ∨ t = .bool) ∧ OperandAt store t o) ∨ ∃ S, t = .struct S ∧ ∃ v, o = .val v ∧ WholeValue prog t v

/-- The call step suffices for both a construction used as a result and
one used as an operand. Both forms of constructor return a value directly. -/
theorem structRuns_of_call {prog : Program} {ctx : EvalContext prog} {vars : List VarState} {env : Env} {S : Name} {args : List Expr}
    (cons : constructs prog S = true)
    (step : CallRunsAt prog ctx vars env S args (fun r => ∃ v, r = .value v ∧ WholeValue prog (.struct S) v)) :
    StructRunsAt prog ctx vars env (.call S args) (.struct S) := by
  intro building fuel m calls frame
  have result := evalResult_call (fuel := fuel) fun n lt => step n m (ctx.mono calls (Nat.le_of_lt lt)) frame
  refine ⟨result fuel (Nat.le_refl _), ?_⟩
  cases fuel with
  | zero => exact Executes.out _ _
  | succ n =>
    exact constructOperand (by simp [Interp.lateCall, Check.lateGetter_of_none prog (calleeMethod_constructs cons)]) rfl
      (result n (Nat.le_succ n))

/-- A construction of a struct of the fragment whose arguments run at the
types of its fields gives a whole value of the struct, as a result and
as an operand. -/
theorem constructRuns {prog : Program} {ctx : EvalContext prog} {vars : List VarState} {env : Env} {S : Name} {sd : StructDecl}
    {args : List Expr} (found : Check.Declares prog S sd) (cons : constructs prog S = true)
    (noInit : sd.init = none) (arity : args.length = sd.fields.length) (bare : ∀ a ∈ args, Uncopied a)
    (runs : ∀ a d, (a, d) ∈ args.zip sd.fields → TypedRunsAt prog ctx vars env a d.2) :
    StructRunsAt prog ctx vars env (.call S args) (.struct S) := by
  have parts := cons
  simp only [constructs, Bool.and_eq_true, Option.any_eq_true] at parts
  obtain ⟨-, sd', found', _, part⟩ := parts
  cases found.unique ⟨found', found.2⟩
  rw [noInit] at part
  have fieldTys := (Bool.and_eq_true_iff.mp part).2
  have tys : ∀ d ∈ sd.fields, (d.2 = .int ∨ d.2 = .bool) ∨ ∃ S', d.2 = .struct S' := by
    intro d mem
    have := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp fieldTys d mem)).1).1
    simp only [Bool.or_eq_true, beq_iff_eq] at this
    rcases this with (h | h) | h
    · exact .inl (.inl h)
    · exact .inl (.inr h)
    · split at h
      · exact .inr ⟨_, ‹_›⟩
      · cases h
  have keepQ : ∀ t o s s', FieldOperand prog t o s → OverwritesAt ctx.fields env s s' → FieldOperand prog t o s' :=
    fun t o s s' h ext => h.imp (fun ⟨sc, op⟩ => ⟨sc, op.overwrite ext⟩) id
  have load (n : Nat) : ∀ t o (m' : Machine), FieldOperand prog t o m'.store → FieldReads prog n env t o m' := by
    intro t o m' h
    rcases h with ⟨sc, op⟩ | ⟨S', rfl, v, rfl, whole⟩
    · exact ⟨.scalar (op.value sc), op.loadExact prog n env, fun _ => by cases op <;> rfl⟩
    · refine ⟨whole, ?_, fun _ => rfl⟩
      cases n with
      | zero => exact ReadOnly.out _ _
      | succ k => exact (ReadOnly.pure _ m').nested 1
  have each {building : Bool} (n : Nat) (calls : ctx.ready n) : ∀ a t, (a, t) ∈ args.zip (sd.fields.map (·.2)) →
      ∀ m' : Machine, ScalarFrameAt ctx.parts prog m'.store vars env building →
      Executes (evalOperand prog n env a) m' (fun o s => FieldOperand prog t o s ∧
        OverwritesAt ctx.fields env m'.store s) := by
    intro a t mem m' frame
    obtain ⟨d, hd, rfl⟩ : ∃ d, (a, d) ∈ args.zip sd.fields ∧ t = d.2 := by
      rw [List.zip_map_right, List.mem_map] at mem
      obtain ⟨⟨a', d⟩, hm, eq⟩ := mem
      simp only [Prod.map, id, Prod.mk.injEq] at eq
      obtain ⟨rfl, rfl⟩ := eq
      exact ⟨d, hm, rfl⟩
    have run := runs a d hd
    rcases tys d (List.of_mem_zip hd).2 with sc | ⟨S', hS'⟩
    · have value : ValueTy d.2 := by rcases sc with h | h <;> simp [ValueTy, h]
      exact ((run.1 value) n m' calls frame).operand.weaken fun o s ⟨h, grown⟩ => ⟨.inl ⟨sc, h⟩, grown⟩
    · exact ((run.2 S' hS') n m' calls frame).2.weaken fun o s ⟨⟨v, eq, whole⟩, grown⟩ =>
        ⟨.inr ⟨S', hS', v, eq, whole⟩, grown⟩
  apply structRuns_of_call cons
  intro building k m calls frame
  have calls := ctx.mono calls (Nat.le_succ k)
  exact evalConstruct (F := fun s => ScalarFrameAt ctx.parts prog s vars env building)
    (Q := fun t o s => FieldOperand prog t o s) (constructs_ordinary cons) frame.structs found noInit arity bare
    (fun _ _ frame ext => frame.overwrite ext (.inr (ctx.accepted calls))) keepQ (each k calls) (load k)
    (fun _ _ _ h => by
      rcases h with ⟨-, op⟩ | ⟨_, -, _, rfl, -⟩
      · cases op <;> rfl
      · rfl) frame

/-- An eligible initializer call supplies a whole struct.
The smaller budget covers the arguments and construction of the receiver. -/
theorem initializerRuns {prog : Program} {vars : List VarState} {env : Env} {S : Name}
    {sd : StructDecl} {fd : FunDecl} {args : List Expr} (ordinary : Check.OrdinaryCallee S)
    (found : Check.Declares prog S sd)
    (init : sd.init = some fd) (eligible : initializerEligible prog sd fd = true)
    (arguments : ArgsRun prog vars env {fd with params := fd.params.tail} args) :
    CallRunsAt prog (.scalar prog) vars env S args (fun r => ∃ v, r = .value v ∧ WholeValue prog (.struct S) v) := by
  obtain ⟨named, signature, each⟩ := initializerEligible_parts eligible
  obtain rfl := found.name
  intro building k m calls frame
  have calls := SafeCalls.mono calls (Nat.le_succ k)
  exact evalInitializer calls.accepted frame.structs ordinary found init named signature each arguments
    calls (calls.initializers ordinary found init eligible) frame

end MojoGrimoire.Soundness
