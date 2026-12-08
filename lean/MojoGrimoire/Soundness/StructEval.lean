import MojoGrimoire.Soundness.StructConstruct
import MojoGrimoire.Soundness.StructGrammar

/-!
The runs of the two forms of expression that the struct fragment adds. A
read of a field of a `read` struct parameter finds the parameter's cell,
which holds a whole value of its struct type, and reads the scalar at
the path of its fields: as a value, as a result, and, located but not yet
read, as an operand. A construction evaluates its arguments, each a
scalar expression or a construction of its field's type, and builds a
whole value of its struct.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- A scalar field of a `read` struct parameter is located and read, with
no change, as the scalar of the field's type at its path. -/
theorem fieldRead_run {prog : Program} {vars : List VarState} {env : Env} {p : Place} {x : Name}
    {v : VarState} {u : Ty} {m : Machine} (frame : ScalarFrame prog m.store vars env)
    (found : vars.find? (·.name == x) = some v) (root : placeRoot p = some x)
    (param : v.access = .readOnly ∧ ∃ S, v.ty = .struct S) (typed : pathTy prog v.ty p = some u)
    (scalar : u = .int ∨ u = .bool) :
    ∃ w, ScalarValue u w ∧ ∀ n elements, ReadOnly (do readRef (← placeRef prog n env p) elements) m w := by
  have name : v.name = x := eq_of_beq (List.find?_some (p := fun v : VarState => v.name == x) found)
  obtain ⟨loc, w, lookup, slot, cell⟩ := frame.lookupAny (List.mem_of_find?_eq_some found)
  have whole : WholeValue prog v.ty w := by
    rcases cell with cell | cell
    · obtain ⟨S, hS⟩ := param.2
      have ty := cell.ty
      rw [hS] at ty
      rcases ty with (h | h) | ⟨_, h, -⟩ <;> cases h
    · exact cell.whole
  rw [name] at lookup
  obtain ⟨steps, path⟩ := fieldSteps_of_root root
  have fieldPath := fieldPath_of_typeOf p steps u path (typeOfPath_of_pathTy typed)
  obtain ⟨w', part, hw'⟩ := whole.get fieldPath
  have sw := hw'.toScalar scalar
  refine ⟨w', sw, fun n elements => ?_⟩
  exact (placeRef_fields (prog := prog) lookup m p steps n path).bind
    (readPart (r := {(varBinding loc v).ref with path := (varBinding loc v).ref.path ++ steps})
      (by simpa [varBinding] using slot) (by simpa [varBinding] using part) sw elements)

/-- A read of a scalar field of a `read` struct parameter gives a value,
an operand and a result of the field's type, and changes nothing. -/
theorem fieldRuns {prog : Program} {vars : List VarState} {env : Env} {p : Place} {x : Name}
    {v : VarState} {u : Ty} (found : vars.find? (·.name == x) = some v) (root : placeRoot p = some x)
    (param : v.access = .readOnly ∧ ∃ S, v.ty = .struct S) (typed : pathTy prog v.ty p = some u) (scalar : u = .int ∨ u = .bool) :
    ScalarRuns prog vars env (.place p) u := by
  intro fuel m calls frame
  have name : v.name = x := eq_of_beq (List.find?_some (p := fun v : VarState => v.name == x) found)
  obtain ⟨loc, w, lookup, slot, cell⟩ := frame.lookupAny (List.mem_of_find?_eq_some found)
  have whole : WholeValue prog v.ty w := by
    rcases cell with cell | cell
    · obtain ⟨S, hS⟩ := param.2
      have ty := cell.ty
      rw [hS] at ty
      rcases ty with (h | h) | ⟨_, h, -⟩ <;> cases h
    · exact cell.whole
  rw [name] at lookup
  obtain ⟨steps, path⟩ := fieldSteps_of_root root
  have fieldPath := fieldPath_of_typeOf p steps u path (typeOfPath_of_pathTy typed)
  obtain ⟨w', part, hw'⟩ := whole.get fieldPath
  have sw := hw'.toScalar scalar
  have value (k : Nat) : Gives (evalExpr prog k env (.place p)) m (ValueOf u) := by
    obtain ⟨r, hr, read⟩ := fieldValue (prog := prog) (b := varBinding loc v) lookup rfl slot whole path
      fieldPath scalar k
    exact ⟨r, hr.valueOf, read⟩
  refine ⟨(value fuel).exec, ?_, ?_⟩
  · cases fuel with
    | zero => exact Executes.out _ _
    | succ n =>
      have locate := placeRef_fields (prog := prog) lookup m p steps n path
      have operand : ReadOnly (evalOperand prog (n + 1) env (.place p)) m
          (.loc {(varBinding loc v).ref with path := (varBinding loc v).ref.path ++ steps}) := by
        simp only [evalOperand]
        exact (locate.bind (ReadOnly.pure (Operand.loc _) m)).nested 1
      refine (Gives.exec (q := OperandAt m.store u) ⟨_, ?_, operand⟩).weaken
        fun _ _ ⟨h, grown⟩ => ⟨h.overwrite grown, grown⟩
      exact .loc (by simpa [varBinding] using slot) (by simpa [varBinding] using part) sw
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

/-- A construction of a struct of the fragment whose arguments run at the
types of its fields gives a whole value of the struct, as a result and
as an operand. -/
theorem constructRuns {prog : Program} {vars : List VarState} {env : Env} {S : Name} {sd : StructDecl}
    {args : List Expr} (found : findStruct prog S = some sd) (cons : constructs prog S = true)
    (arity : args.length = sd.fields.length)
    (runs : ∀ a d, (a, d) ∈ args.zip sd.fields → TypedRuns prog vars env a d.2) :
    StructRuns prog vars env (.call S args) (.struct S) := by
  have parts := cons
  simp only [constructs, Bool.and_eq_true, Option.any_eq_true] at parts
  obtain ⟨-, sd', found', ⟨⟨⟨-, noInit⟩, -⟩, fieldTys⟩⟩ := parts
  rw [found] at found'
  cases found'
  simp only [Option.isNone_iff_eq_none] at noInit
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
  have each (n : Nat) (calls : SafeCalls prog n) : ∀ a t, (a, t) ∈ args.zip (sd.fields.map (·.2)) →
      ∀ m' : Machine, ScalarFrame prog m'.store vars env →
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
  have result (n : Nat) (calls : SafeCalls prog n) (m : Machine) (frame : ScalarFrame prog m.store vars env) :
      Executes (evalResult prog n env (.call S args)) m
        (fun r s => (∃ v, r = .value v ∧ WholeValue prog (.struct S) v) ∧ Overwrites env m.store s) := by
    match n, calls with
    | 0, _ => exact Executes.out _ _
    | 1, _ => exact constructResult (by rw [evalCall]; exact Executes.out _ _)
    | k + 2, calls =>
      exact constructResult (evalConstruct (F := fun s => ScalarFrame prog s vars env)
        (Q := fun t o s => FieldOperand prog t o s) found noInit arity
        (fun _ _ frame ext => frame.overwrite ext) keepQ
        (fun a t mem m' frame => (each k (calls.mono (by omega)) a t mem m' frame).weaken
          fun o s h => h) (load k) frame)
  intro fuel m calls frame
  refine ⟨result fuel calls m frame, ?_⟩
  cases fuel with
  | zero => exact Executes.out _ _
  | succ n =>
    exact constructOperand (by simp [Interp.lateCall, Check.lateGetter_of_none prog (calleeMethod_constructs cons)])
      (result n (calls.mono (Nat.le_succ n)) m frame)

end MojoGrimoire.Soundness
