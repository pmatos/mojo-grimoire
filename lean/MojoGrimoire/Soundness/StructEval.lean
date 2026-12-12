import MojoGrimoire.Soundness.InitializerCall
import MojoGrimoire.Soundness.StructConstruct
import MojoGrimoire.Soundness.StructGrammar

/-!
The runs of the two forms of expression that the struct fragment adds. A
read of a field of a `read` struct parameter finds the parameter's cell,
which holds a whole value of its struct type, and reads the scalar at
the path of its fields: as a value, as a result, and, located but not yet
read, as an operand. For a receiver under construction it suffices that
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
    simp only [fieldSteps, Option.map_eq_some_iff] at h
    obtain ⟨⟨y, inner⟩, hq, eq⟩ := h
    simp only [Prod.mk.injEq] at eq
    rw [← eq.2, fieldSteps_path hq, Check.splitPlace_field]
    simp [(splitPlace_fields hq).2]
  | .index .., _, _, h | .transferred _, _, _, h => by simp [fieldSteps] at h

/-- A scalar field of a read-only parameter or an initialized part
of the receiver gives a value, a location and a result of its type. -/
theorem fieldRuns {prog : Program} {vars : List VarState} {env : Env} {p : Place} {x : Name}
    {v : VarState} {u : Ty} (found : vars.find? (·.name == x) = some v) (root : placeRoot p = some x)
    (param : (v.access = .readOnly ∨ v.access = .constructing ∧ initialized v.uninit (splitPlace p).2 = true) ∧
      ∃ S, v.ty = .struct S) (typed : pathTy prog v.ty p = some u) (scalar : u = .int ∨ u = .bool) :
    ScalarRuns prog vars env (.place p) u := by
  intro building fuel m calls frame
  have name : v.name = x := eq_of_beq (List.find?_some (p := fun v : VarState => v.name == x) found)
  obtain ⟨steps, path⟩ := fieldSteps_of_root root
  have fieldPath := fieldPath_of_typeOf p steps u path (typeOfPath_of_pathTy typed)
  have read : ∃ (b : Binding) (w : Value), env.lookup v.name = some b ∧ partAt m.store b.ref = some w ∧
      ∃ part, w.get steps = some part ∧ WholeValue prog u part := by
    rcases param.1 with ro | ⟨out, filled⟩
    · obtain ⟨r, w, lookup, held, cell⟩ := frame.lookupAny (List.mem_of_find?_eq_some found) (.inr (.inl ro))
      rcases cell with ⟨-, cell⟩ | ⟨cell, -⟩
      · obtain ⟨S, hS⟩ := param.2
        have ty := cell.ty
        rw [hS] at ty
        rcases ty with (h | h) | ⟨_, h, -⟩ <;> cases h
      · exact ⟨_, w, lookup, held, cell.whole.get fieldPath⟩
    · obtain ⟨b, lookup, extra⟩ := frame.refBindings v (List.mem_of_find?_eq_some found) (by simp [ScalarAccess, out])
      cases building with
      | false =>
        obtain ⟨⟨_, _, _, _, alias⟩, -⟩ := extra
        rw [out] at alias
        cases alias
      | true =>
        obtain ⟨-, -, atRoot, w, slot, -, ready⟩ := extra
        rw [fieldSteps_path path] at fieldPath ⊢
        exact ⟨b, w, lookup, by simp [partAt, atRoot, slot, Value.get], ready fieldPath filled⟩
  obtain ⟨b, w, lookup, held, w', part, hw'⟩ := read
  rw [name] at lookup
  have sw := hw'.toScalar scalar
  have value (k : Nat) : Gives (evalExpr prog k env (.place p)) m (ValueOf u) := by
    obtain ⟨r, hr, read⟩ := fieldValue (prog := prog) lookup held path part sw k
    exact ⟨r, hr.valueOf, read⟩
  refine ⟨(value fuel).exec, ?_, ?_⟩
  · cases fuel with
    | zero => exact Executes.out _ _
    | succ n =>
      have locate := placeRef_fields (prog := prog) lookup m p steps n path
      have operand : ReadOnly (evalOperand prog (n + 1) env (.place p)) m
          (.loc {b.ref with path := b.ref.path ++ steps}) := by
        simp only [evalOperand]
        exact (locate.bind (ReadOnly.pure (Operand.loc _) m)).nested 1
      refine (Gives.exec (q := OperandAt m.store u) ⟨_, ?_, operand⟩).weaken
        fun _ _ ⟨h, grown⟩ => ⟨h.overwrite grown, grown⟩
      obtain ⟨cell, slot, inner⟩ := Option.bind_eq_some_iff.mp held
      exact .loc slot (by simp [Value.get_append, inner, part]) sw
  · cases fuel with
    | zero => exact Executes.out _ _
    | succ n =>
      have direct : evalResult prog (n + 1) env (.place p) =
          nested 1 (do pure (.value (← evalExpr prog n env (.place p)))) := by
        simp only [evalResult, explicitBuiltinCopy]
      rw [direct]
      exact Gives.exec (((value n).bind fun v h => Gives.pure (post := Returns _) m ⟨v, rfl, h⟩).nested 1)

/-- What a construction's argument is, once evaluated, at the type of its
field: an operand of a scalar type, or the value of a struct type. -/
def FieldOperand (prog : Program) (t : Ty) (o : Operand) (store : Array Value) : Prop :=
  ((t = .int ∨ t = .bool) ∧ OperandAt store t o) ∨ ∃ S, t = .struct S ∧ ∃ v, o = .val v ∧ WholeValue prog t v

/-- The call step suffices for both a construction used as a result and
one used as an operand. Both forms of constructor return a value directly. -/
theorem structRuns_of_call {prog : Program} {vars : List VarState} {env : Env} {S : Name} {args : List Expr}
    (cons : constructs prog S = true)
    (step : ∀ {building : Bool} (k : Nat) (m : Machine), SafeCalls prog k →
      ScalarFrame prog m.store vars env building →
      Executes (evalCall prog (k + 1) env (.call S args) [] [] [] false) m
        (fun r s => (∃ v, r = .value v ∧ WholeValue prog (.struct S) v) ∧ Overwrites env m.store s)) :
    StructRuns prog vars env (.call S args) (.struct S) := by
  have result {building : Bool} (n : Nat) (calls : SafeCalls prog n) (m : Machine) (frame : ScalarFrame prog m.store vars env building) :
      Executes (evalResult prog n env (.call S args)) m
        (fun r s => (∃ v, r = .value v ∧ WholeValue prog (.struct S) v) ∧ Overwrites env m.store s) := by
    match n, calls with
    | 0, _ => exact Executes.out _ _
    | 1, _ => exact constructResult (by rw [evalCall]; exact Executes.out _ _)
    | k + 2, calls => exact constructResult (step k m (calls.mono (by omega)) frame)
  intro building fuel m calls frame
  refine ⟨result fuel calls m frame, ?_⟩
  cases fuel with
  | zero => exact Executes.out _ _
  | succ n =>
    exact constructOperand (by simp [Interp.lateCall, Check.lateGetter_of_none prog (calleeMethod_constructs cons)])
      (result n (calls.mono (Nat.le_succ n)) m frame)

/-- A construction of a struct of the fragment whose arguments run at the
types of its fields gives a whole value of the struct, as a result and
as an operand. -/
theorem constructRuns {prog : Program} {vars : List VarState} {env : Env} {S : Name} {sd : StructDecl}
    {args : List Expr} (found : findStruct prog S = some sd) (cons : constructs prog S = true)
    (noInit : sd.init = none) (arity : args.length = sd.fields.length)
    (runs : ∀ a d, (a, d) ∈ args.zip sd.fields → TypedRuns prog vars env a d.2) :
    StructRuns prog vars env (.call S args) (.struct S) := by
  have parts := cons
  simp only [constructs, Bool.and_eq_true, Option.any_eq_true] at parts
  obtain ⟨-, sd', found', _, part⟩ := parts
  rw [found] at found'
  cases found'
  rw [noInit] at part
  have fieldTys := (Bool.and_eq_true_iff.mp part).2
  have tys : ∀ d ∈ sd.fields, (d.2 = .int ∨ d.2 = .bool) ∨ ∃ S', d.2 = .struct S' := by
    intro d mem
    have := List.all_eq_true.mp fieldTys d mem
    simp only [Bool.or_eq_true, beq_iff_eq] at this
    rcases this with (h | h) | h
    · exact .inl (.inl h)
    · exact .inl (.inr h)
    · split at h
      · exact .inr ⟨_, ‹_›⟩
      · cases h
  have keepQ : ∀ t o s s', FieldOperand prog t o s → Overwrites env s s' → FieldOperand prog t o s' :=
    fun t o s s' h ext => h.imp (fun ⟨sc, op⟩ => ⟨sc, op.overwrite ext⟩) id
  have load (n : Nat) : ∀ t o (m' : Machine), FieldOperand prog t o m'.store →
      ∃ w, WholeValue prog t w ∧ ReadOnly (loadOperand prog n env o) m' w := by
    intro t o m' h
    rcases h with ⟨sc, op⟩ | ⟨S', rfl, v, rfl, whole⟩
    · exact ⟨_, .scalar (op.value sc), op.loadExact prog n env⟩
    · refine ⟨v, whole, ?_⟩
      cases n with
      | zero => exact ReadOnly.out _ _
      | succ k => exact (ReadOnly.pure _ m').nested 1
  have each {building : Bool} (n : Nat) (calls : SafeCalls prog n) : ∀ a t, (a, t) ∈ args.zip (sd.fields.map (·.2)) →
      ∀ m' : Machine, ScalarFrame prog m'.store vars env building →
      Executes (evalOperand prog n env a) m' (fun o s => FieldOperand prog t o s ∧
        Overwrites env m'.store s) := by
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
  exact evalConstruct (F := fun s => ScalarFrame prog s vars env building)
    (Q := fun t o s => FieldOperand prog t o s) found noInit arity
    (fun _ _ frame ext => frame.overwrite ext) keepQ (each k calls) (load k) frame

/-- A call of an eligible initializer supplies a complete struct, both as
a result and as an operand of the enclosing call. The smaller call budget
covers evaluation of the arguments and construction of the receiver. -/
theorem initializerRuns {prog : Program} {vars : List VarState} {env : Env} {S : Name}
    {sd : StructDecl} {fd : FunDecl} {args : List Expr}
    (found : findStruct prog S = some sd) (cons : constructs prog S = true)
    (init : sd.init = some fd) (eligible : initializerEligible prog sd fd = true)
    (arguments : ArgsRun prog vars env {fd with params := fd.params.tail} args) :
    StructRuns prog vars env (.call S args) (.struct S) := by
  obtain ⟨_, signature, each⟩ := initializerEligible_parts eligible
  obtain rfl := (Check.findStruct_some found).2
  apply structRuns_of_call cons
  intro building k m calls frame
  exact evalInitializer calls.accepted found init signature each arguments
    calls (calls.initializers found init eligible) frame

end MojoGrimoire.Soundness
