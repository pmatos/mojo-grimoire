import MojoGrimoireProofs.Soundness.StructValue
import MojoGrimoireProofs.Soundness.ScalarOrder
import MojoGrimoireProofs.Soundness.ScalarBind

/-!
A construction `S(args)` of a struct `S` that is `@fieldwise_init` and
declares no `__init__`. Its arguments are evaluated left to right, each
from the store the one before it leaves, then each is read, and the struct
is built from the values read, one for each field, in the order of the
fields. When each argument runs to an operand that reads as a whole value
of its field's type, the construction gives a whole value of the struct.

The lemmas take what holds of the caller's store, `F`, and of an
evaluated argument, `Q`, as parameters: each holds of a store that
overwrites one where it held, so that a call in a later argument, which
may overwrite the scalars of the caller's variables, keeps them.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- Evaluating the expressions `args` as operands, left to right, each
from the store the one before it leaves, gives for each an operand of
which `Q` holds at its type in `tys`, in the store the last one leaves. -/
theorem operandsRun {fields : List Ref} {prog : Program} {n : Nat} {env : Env} {F : Array Value → Prop}
    {Q : Ty → Operand → Array Value → Prop}
    (keepF : ∀ s s', F s → OverwritesAt fields env s s' → F s')
    (keepQ : ∀ t o s s', Q t o s → OverwritesAt fields env s s' → Q t o s') :
    ∀ (args : List Expr) (tys : List Ty) (m : Machine), args.length = tys.length →
      (∀ a t, (a, t) ∈ args.zip tys → ∀ m' : Machine, F m'.store →
        Executes (evalOperand prog n env a) m' (fun o s => Q t o s ∧ OverwritesAt fields env m'.store s)) →
      F m.store →
      Executes (args.mapM (evalOperand prog n env)) m
        (fun os s => os.length = tys.length ∧ (∀ p ∈ os.zip tys, Q p.2 p.1 s) ∧ OverwritesAt fields env m.store s)
  | [], [], m, _, _, _ => Executes.pure ⟨rfl, by simp, OverwritesAt.refl _ _⟩
  | [], _ :: _, _, len, _, _ | _ :: _, [], _, len, _, _ => by simp at len
  | a :: rest, t :: tys, m, len, each, frame => by
    rw [List.mapM_cons]
    refine (each a t (.head _) m frame).bind fun o s ⟨qo, grown⟩ => ?_
    refine Executes.bind (operandsRun keepF keepQ rest tys s (by simpa using len)
      (fun b u mem => each b u (.tail _ mem)) (keepF _ _ frame grown)) fun os s' ⟨l, qs, later⟩ => ?_
    refine Executes.pure ⟨by simp [l], fun p mem => ?_, grown.trans later⟩
    simp only [List.zip_cons_cons, List.mem_cons] at mem
    rcases mem with rfl | mem
    · exact keepQ _ _ _ _ qo later
    · exact qs p mem

/-- What holds of each operand paired with the type it is evaluated at
holds of the value read from it paired with its declared field. -/
theorem zip_map_zip {α β γ δ : Type} {P : β → γ → Prop} (f : δ → β) (g : α × β → γ) :
    ∀ (os : List α) (ds : List δ), os.length = ds.length → (∀ p ∈ os.zip (ds.map f), P p.2 (g p)) →
      ∀ q ∈ ((os.zip (ds.map f)).map g).zip ds, P (f q.2) q.1
  | [], [], _, _ => by simp
  | [], _ :: _, len, _ | _ :: _, [], len, _ => by simp at len
  | o :: os, d :: ds, len, h => by
    intro q mem
    simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at mem
    rcases mem with rfl | mem
    · exact h (o, f d) (.head _)
    · exact zip_map_zip f g os ds (by simpa using len) (fun p hp => h p (.tail _ hp)) q mem

/-- Values read for the declared fields `ds`, each whole at its field's
type, make whole fields. -/
theorem wholeFields_zip {prog : Program} :
    ∀ (ds : List (Name × Ty)) (vs : List Value), vs.length = ds.length →
      (∀ p ∈ vs.zip ds, WholeValue prog p.2.2 p.1) →
      WholeFields prog ds ((ds.zip vs).map fun p => (p.1.1, p.2))
  | [], [], _, _ => .nil
  | [], _ :: _, len, _ | _ :: _, [], len, _ => by simp at len
  | (x, t) :: ds, v :: vs, len, each =>
    .cons (each (v, (x, t)) (.head _)) (wholeFields_zip ds vs (by simpa using len)
      fun p mem => each p (.tail _ mem))

/-- Values read for the declared fields `ds`, each whole at its field's
type, make whole fields narrowed to their types. -/
theorem wholeFields_zip_narrow {prog : Program} :
    ∀ (ds : List (Name × Ty)) (vs : List Value), vs.length = ds.length →
      (∀ p ∈ vs.zip ds, WholeValue prog p.2.2 p.1) →
      WholeFields prog ds ((ds.zip vs).map fun p => (p.1.1, p.2.narrow))
  | [], [], _, _ => .nil
  | [], _ :: _, len, _ | _ :: _, [], len, _ => by simp at len
  | (x, t) :: ds, v :: vs, len, each =>
    .cons (each (v, (x, t)) (.head _)).narrow (wholeFields_zip_narrow ds vs (by simpa using len)
      fun p mem => each p (.tail _ mem))

/-- Once evaluation supplies a readable operand for each field, loading
in rank order and narrowing yield a whole struct without changing the
machine. The operands may have been produced by effectful arguments. -/
theorem readFieldValues {prog : Program} {n : Nat} {env : Env} {S : Name} {sd : StructDecl}
    {os : List Operand} {m : Machine} (found : findStruct prog S = some sd)
    (size : os.length = (sd.fields.map (·.2)).length)
    (values : ∀ p ∈ os.zip (sd.fields.map (·.2)),
      ∃ v, WholeValue prog p.2 v ∧ ReadOnly (loadOperand prog n env p.1) m v) :
    Gives (loadFirst (fun x => fieldRank x.fst x.snd) (fun x => loadOperand prog n env x.fst)
      (os.zip (sd.fields.map (·.2)))) m (fun vs =>
        WholeValue prog (.struct S) (.struct sd.name ((sd.fields.zip vs).map
          fun x => (x.1.fst, x.snd.narrow)))) := by
  classical
  let g : Operand × Ty → Value := fun p =>
    if h : p ∈ os.zip (sd.fields.map (·.2)) then (values p h).choose else .none
  have pairs : ∀ p ∈ os.zip (sd.fields.map (·.2)),
      WholeValue prog p.2 (g p) ∧ ReadOnly (loadOperand prog n env p.1) m (g p) := by
    intro p mem
    simp only [g, mem, dite_true]
    exact (values p mem).choose_spec
  have loads := loadFirst_read (fun x => fieldRank x.fst x.snd) (fun x => loadOperand prog n env x.fst) g
    (os.zip (sd.fields.map (·.2))) m (fun p mem => (pairs p mem).2) fun p _ => by
      unfold fieldRank; split <;> (try split) <;> (try split) <;> simp
  let result := Value.struct sd.name ((sd.fields.zip ((os.zip (sd.fields.map (·.2))).map g)).map
    fun x => (x.1.fst, x.snd.narrow))
  have whole : WholeValue prog (.struct S) result := by
    unfold result
    rw [(Check.findStruct_some found).2]
    refine .struct found (wholeFields_zip_narrow _ _ (by simp [size]) ?_)
    exact zip_map_zip (P := WholeValue prog) (·.2) g os sd.fields (by simpa using size)
      fun p mem => (pairs p mem).1
  exact ⟨_, whole, loads⟩

/-- A construction of the struct `S`, `@fieldwise_init` with no
`__init__`, whose arguments each run to an operand that reads as a whole
value of its field's type, gives a whole value of `S`, and overwrites
only what its arguments overwrite. -/
theorem evalConstruct {fields : List Ref} {prog : Program} {n : Nat} {env : Env} {S : Name} {sd : StructDecl}
    {args : List Expr} {m : Machine} {F : Array Value → Prop} {Q : Ty → Operand → Array Value → Prop}
    (found : findStruct prog S = some sd) (noInit : sd.init = none)
    (len : args.length = sd.fields.length)
    (keepF : ∀ s s', F s → OverwritesAt fields env s s' → F s')
    (keepQ : ∀ t o s s', Q t o s → OverwritesAt fields env s s' → Q t o s')
    (each : ∀ a t, (a, t) ∈ args.zip (sd.fields.map (·.2)) → ∀ m' : Machine, F m'.store →
      Executes (evalOperand prog n env a) m' (fun o s => Q t o s ∧ OverwritesAt fields env m'.store s))
    (load : ∀ t o (m' : Machine), Q t o m'.store →
      ∃ w, WholeValue prog t w ∧ ReadOnly (loadOperand prog n env o) m' w)
    (frame : F m.store) :
    Executes (evalCall prog (n + 1) env (.call S args) [] [] [] false) m
      (fun r s => (∃ v, r = .value v ∧ WholeValue prog (.struct S) v) ∧ OverwritesAt fields env m.store s) := by
  simp only [evalCall, found, noInit, List.isEmpty_nil, ite_true, List.filter_nil, Bool.false_and,
    Bool.false_eq_true, ite_false]
  refine Executes.nested 1 ?_
  refine (operandsRun keepF keepQ args (sd.fields.map (·.2)) m (by simpa using len) each frame).bind
    fun os s ⟨lens, qs, grown⟩ => ?_
  obtain ⟨vs, whole, loads⟩ := readFieldValues (n := n) (env := env) (m := s) found lens
    (fun p mem => load _ _ s (qs p mem))
  have drop := dropEmptyRead prog n env s
  have made := ReadOnly.pure () s
  have result := ReadOnly.pure (Result.value (Value.struct sd.name
    ((sd.fields.zip vs).map fun x => (x.1.fst, x.snd.narrow)))) s
  simp only [dropMade, madeBy, writeBacks]
  exact (loads.bind (drop.bind ((drop.bind made).bind (result.bind
    (drop.bind result))))).executes.weaken fun r store ⟨eq, same⟩ =>
      ⟨⟨_, eq, whole⟩, same ▸ grown⟩

/-- A call used as a result gives the result of the call step. -/
theorem constructResult {prog : Program} {n : Nat} {env : Env} {S : Name} {args : List Expr}
    {m : Machine} {post : Result → Array Value → Prop}
    (run : Executes (evalCall prog n env (.call S args) [] [] [] false) m post) :
    Executes (evalResult prog (n + 1) env (.call S args)) m post := by
  simp only [evalResult]
  exact run.nested 1

/-- If a call returns a value and has no late getter, that value
supplies the operand immediately. This includes both forms of construction. -/
theorem constructOperand {prog : Program} {n : Nat} {env : Env} {S : Name} {args : List Expr}
    {m : Machine} {P : Value → Prop} {Q : Array Value → Prop}
    (late : Interp.lateCall prog (.call S args) = none)
    (run : Executes (evalResult prog n env (.call S args)) m (fun r s => (∃ v, r = .value v ∧ P v) ∧ Q s)) :
    Executes (evalOperand prog (n + 1) env (.call S args)) m (fun o s => (∃ v, o = .val v ∧ P v) ∧ Q s) := by
  rw [operandNow n (by simp) (by simp) (by simp) (by simp) (by simp) late]
  refine Executes.nested 1 (run.bind fun r s ⟨⟨v, hv, pv⟩, qs⟩ => ?_)
  subst hv
  exact Executes.pure ⟨⟨v, rfl, pv⟩, qs⟩

/-- A construction passed to a `read` parameter of a struct type that is
not used by value is evaluated into a temporary of its own: a new cell at
the end of the store that the construction leaves, which holds its value,
passed to the parameter. -/
theorem prepareConstruct {prog : Program} {locate : Place → EvalM Ref} {operand : Expr → EvalM Operand}
    {result copyResult : Expr → EvalM Result} {prm : Param} {f : Name} {args : List Expr} {m : Machine}
    {P : Value → Prop} {Q : Array Value → Prop} (conv : prm.conv = .read)
    (byRef : passedByValue prog prm = false) (late : Interp.lateCall prog (.call f args) = none)
    (run : Executes (result (.call f args)) m (fun r s => (∃ v, r = .value v ∧ P v) ∧ Q s)) :
    Executes (prepareArg prog locate operand result copyResult prm (.call f args)) m
      (fun p s => ∃ s0 v, Q s0 ∧ P v ∧ p = .arg (.temp ⟨s0.size, []⟩) ∧ s = s0.push v) := by
  unfold prepareArg
  simp only [conv, late]
  refine run.bind fun r s ⟨⟨v, hv, pv⟩, qs⟩ => ?_
  subst hv
  simp only [byRef, Bool.false_eq_true, ite_false]
  exact (allocRoot v s).bind fun r store ⟨hr, hs⟩ => Executes.pure ⟨s.store, v, qs, pv, by rw [hr], hs⟩

end MojoGrimoire.Soundness
