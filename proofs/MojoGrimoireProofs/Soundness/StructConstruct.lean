import MojoGrimoireProofs.Soundness.StructValue
import MojoGrimoireProofs.Soundness.ScalarOrder
import MojoGrimoireProofs.Soundness.ScalarBind
import MojoGrimoireProofs.Soundness.Uncopied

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

/-- Without a move initializer, moving a value is the value itself. -/
theorem moved_plain {prog : Program} (structs : PlainStructs prog) (fuel : Nat) (ev : Evaluators) (t : Option Ty) (v : Value) :
    moved prog fuel ev t v = pure v := by
  have none : ownsInits prog false = false := by
    simp only [ownsInits, declaresInit, Bool.false_eq_true, ite_false, List.any_eq_false]
    intro sd mem
    simp [(structs.noInits sd mem).2]
  simp [moved, none]

/-- Without a move initializer, moving the fields of a value into place is
the value itself. -/
theorem fieldsMoved_plain {prog : Program} (structs : PlainStructs prog) (fuel : Nat) (ev : Evaluators)
    (sd : StructDecl) (v : Value) : fieldsMoved prog fuel ev sd v = pure v := by
  cases v with
  | struct s fs =>
    have same : (fs.mapM fun (p : Name × Value) => (do pure (p.1, ← moved prog fuel ev (sd.fields.lookup p.1) p.2) : EvalM (Name × Value))) =
        pure fs := by
      simp [moved_plain structs]
    unfold fieldsMoved
    exact (congrArg (· >>= _) same).trans (pure_bind _ _)
  | _ => rfl

/-- Evaluating the expressions `args` as operands, left to right, each
from the store the one before it leaves, gives for each an operand of
which `Q` holds at its type in `tys`, in the store the last one leaves. -/
theorem operandsRun {fields : List Ref} {operand : Expr → EvalM Operand} {env : Env} {F : Array Value → Prop}
    {Q : Ty → Operand → Array Value → Prop}
    (keepF : ∀ s s', F s → OverwritesAt fields env s s' → F s')
    (keepQ : ∀ t o s s', Q t o s → OverwritesAt fields env s s' → Q t o s') :
    ∀ (args : List Expr) (tys : List Ty) (made : List (Operand × Expr)) (m : Machine), args.length = tys.length →
      (∀ a t, (a, t) ∈ args.zip tys → ∀ m' : Machine, F m'.store →
        Executes (operand a) m' (fun o s => Q t o s ∧ OverwritesAt fields env m'.store s)) →
      F m.store →
      Executes (operandsReleasing.go env operand args made) m
        (fun os s => ∃ new, os = made.reverse.map (·.1) ++ new ∧ new.length = tys.length ∧
          (∀ p ∈ new.zip tys, Q p.2 p.1 s) ∧ OverwritesAt fields env m.store s)
  | [], [], _, m, _, _, _ => Executes.pure ⟨[], by simp, rfl, by simp, OverwritesAt.refl _ _⟩
  | [], _ :: _, _, _, len, _, _ | _ :: _, [], _, _, len, _, _ => by simp at len
  | a :: rest, t :: tys, made, m, len, each, frame => by
    unfold operandsReleasing.go
    refine (each a t (.head _) m frame).releasing.bind fun o s ⟨qo, grown⟩ => ?_
    refine (operandsRun keepF keepQ rest tys ((o, a) :: made) s (by simpa using len)
      (fun b u mem => each b u (.tail _ mem)) (keepF _ _ frame grown)).weaken fun os s' ⟨new, eq, l, qs, later⟩ => ?_
    refine ⟨o :: new, by simp [eq], by simp [l], fun p mem => ?_, grown.trans later⟩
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

/-- An operand is read in one of the three rounds. -/
theorem fieldRank_range (prog : Program) (trivial : Thunk (List Name)) (s : Name) (o : Operand) (t : Ty) :
    1 ≤ fieldRank prog trivial s o t ∧ fieldRank prog trivial s o t ≤ 3 := by
  have copy : 1 ≤ o.copyRank ∧ o.copyRank ≤ 3 := by cases o <;> simp [Operand.copyRank, Operand.rank]
  have read : 1 ≤ o.rank ∧ o.rank ≤ 3 := by cases o <;> simp [Operand.rank]
  unfold fieldRank
  generalize (isTupleName s && _) = first
  cases first
  · simp only [Bool.false_eq_true, ite_false]
    split <;> assumption
  · simp

/-- A read-only computation may look at the machine first. -/
theorem ReadOnly.look {α : Type} {m : Machine} {a : α} {next : Machine → EvalM α}
    (read : ∀ depth, ReadOnly (next {m with depth, deferred := []}) m a) : ReadOnly (get >>= next) m a := by
  intro depth alone
  unfold ReadsAs
  rw [runReadBind]
  exact read depth depth alone

/-- An operand that reads from `store` as a whole value of the type `t`,
with no change, and waits for no getter. -/
def FieldReads (prog : Program) (n : Nat) (env : Env) (t : Ty) (o : Operand) (m : Machine) : Prop :=
  WholeValue prog t (operandValue m.store o) ∧
    ReadOnly (loadOperand prog n env o) m (operandValue m.store o) ∧ ∀ call, stageWith call o = pure none

/-- Once evaluation supplies a readable operand for each field, none of
which waits for a getter, loading in rank order and narrowing yield a whole
struct without changing the machine. The operands may have been produced by
effectful arguments. -/
theorem readFieldValues {prog : Program} {n : Nat} {env : Env} {S : Name} {sd : StructDecl}
    {os : List Operand} {m : Machine} (destroy : Value → EvalM Unit) (call : GetterCall)
    (found : Check.Declares prog S sd) (size : os.length = (sd.fields.map (·.2)).length)
    (values : ∀ p ∈ os.zip (sd.fields.map (·.2)), FieldReads prog n env p.2 p.1 m) :
    Gives (do
      let trivial := (← get).trivial
      let ranked := os.zipWith (fun o (_, t) =>
        (o, fieldRank prog trivial sd.name o t, Check.copiedField prog trivial t, t)) sd.fields
      let vs ← loadOrRelease (·.2.1) (loadOperand prog n env ·.1) (fun _ => destroy)
        (fun x => (searchTemps x.1).reverse.forM destroy) ranked []
        (stage := fun x => do
          if x.2.2.1 = true then pure none else pure ((← stageWith call x.1).map (·, 2, false, x.2.2.2)))
      pure (Value.struct sd.name (inTurn [] (sd.fields.zip vs) |>.map fun ((x, _), v) => (x, v.narrow)))) m
      (fun v => WholeValue prog (.struct S) v) := by
  let trivial := m.trivial
  let mark : Operand × Ty → Operand × Nat × Bool × Ty := fun p =>
    (p.1, fieldRank prog trivial sd.name p.1 p.2, Check.copiedField prog trivial p.2, p.2)
  have ranked : (os.zipWith (fun o (d : Name × Ty) =>
      (o, fieldRank prog trivial sd.name o d.2, Check.copiedField prog trivial d.2, d.2)) sd.fields) =
      (os.zip (sd.fields.map (·.2))).map mark := by
    simp only [List.zip, List.map_zipWith, mark, List.zipWith_map_right]
  have entry : ∀ x ∈ (os.zip (sd.fields.map (·.2))).map mark,
      ∃ t, FieldReads prog n env t x.1 m ∧ 1 ≤ x.2.1 ∧ x.2.1 ≤ 3 := by
    intro x mem
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp mem
    exact ⟨p.2, values p hp, fieldRank_range _ _ _ _ _⟩
  have loads := loadOrRelease_read (fun x : Operand × Nat × Bool × Ty => x.2.1) (fun x => loadOperand prog n env x.1)
    (fun x => operandValue m.store x.1) (fun _ => destroy) (fun x => (searchTemps x.1).reverse.forM destroy)
    ((os.zip (sd.fields.map (·.2))).map mark) m
    (fun x => do if x.2.2.1 = true then pure none else pure ((← stageWith call x.1).map (·, 2, false, x.2.2.2)))
    (fun x mem => (entry x mem).choose_spec.1.2.1) (fun x mem => (entry x mem).choose_spec.2)
    (fun x mem => by
      have := (entry x mem).choose_spec.1.2.2 call
      split
      · rfl
      · rw [this]; rfl)
  refine ⟨.struct sd.name ((sd.fields.zip (((os.zip (sd.fields.map (·.2))).map mark).map
    fun x => operandValue m.store x.1)).map fun x => (x.1.fst, x.snd.narrow)), ?_, ReadOnly.look fun depth => ?_⟩
  rotate_left
  · change ReadOnly (loadOrRelease _ _ _ _ (os.zipWith (fun o (d : Name × Ty) =>
      (o, fieldRank prog trivial sd.name o d.2, Check.copiedField prog trivial d.2, d.2)) sd.fields) _ _ >>= _) _ _
    rw [ranked]
    exact loads.bind (ReadOnly.pure _ _)
  · rw [found.name]
    refine .struct found (wholeFields_zip_narrow _ _ (by simp [size]) ?_)
    rw [List.map_map]
    exact zip_map_zip (P := WholeValue prog) (·.2) (fun p => operandValue m.store p.1) os sd.fields
      (by simpa using size) fun p mem => (values p mem).1

/-- The arguments of a fieldwise construction, evaluated and then read, give
a whole value of the struct. -/
theorem fieldwiseRun {fields : List Ref} {prog : Program} {operand : Expr → EvalM Operand} {n : Nat} {env : Env} {S : Name} {sd : StructDecl}
    {args : List Expr} {m : Machine} {F : Array Value → Prop} {Q : Ty → Operand → Array Value → Prop}
    (destroy : Value → EvalM Unit) (call : GetterCall) (found : Check.Declares prog S sd)
    (len : args.length = sd.fields.length)
    (keepF : ∀ s s', F s → OverwritesAt fields env s s' → F s')
    (keepQ : ∀ t o s s', Q t o s → OverwritesAt fields env s s' → Q t o s')
    (each : ∀ a t, (a, t) ∈ args.zip (sd.fields.map (·.2)) → ∀ m' : Machine, F m'.store →
      Executes (operand a) m' (fun o s => Q t o s ∧ OverwritesAt fields env m'.store s))
    (load : ∀ t o (m' : Machine), Q t o m'.store → FieldReads prog n env t o m')
    (frame : F m.store) :
    Executes (fieldwiseValue prog env sd operand (fun _ => loadOperand prog n env) destroy args call []) m
      (fun v s => WholeValue prog (.struct S) v ∧ OverwritesAt fields env m.store s) := by
  unfold fieldwiseValue operandsReleasing
  refine (operandsRun keepF keepQ args (sd.fields.map (·.2)) [] m (by simpa using len) each frame).bind
    fun os s ⟨new, eq, lens, qs, grown⟩ => ?_
  obtain rfl : os = new := by simpa using eq
  obtain ⟨v, whole, read⟩ := readFieldValues destroy call found lens fun p mem => load _ _ s (qs p mem)
  exact read.executes.weaken fun _ _ ⟨eq, same⟩ => ⟨eq ▸ whole, same ▸ grown⟩

/-- A construction of the struct `S`, `@fieldwise_init` with no
`__init__`, whose arguments each run to an operand that reads as a whole
value of its field's type, gives a whole value of `S`, and overwrites
only what its arguments overwrite. -/
theorem evalConstruct {fields : List Ref} {prog : Program} {n : Nat} {env : Env} {S : Name} {sd : StructDecl}
    {args : List Expr} {m : Machine} {F : Array Value → Prop} {Q : Ty → Operand → Array Value → Prop}
    (ordinary : Check.OrdinaryCallee S) (structs : PlainStructs prog)
    (found : Check.Declares prog S sd) (noInit : sd.init = none)
    (len : args.length = sd.fields.length) (bare : ∀ a ∈ args, Uncopied a)
    (keepF : ∀ s s', F s → OverwritesAt fields env s s' → F s')
    (keepQ : ∀ t o s s', Q t o s → OverwritesAt fields env s s' → Q t o s')
    (each : ∀ a t, (a, t) ∈ args.zip (sd.fields.map (·.2)) → ∀ m' : Machine, F m'.store →
      Executes (evalOperand prog n env a) m' (fun o s => Q t o s ∧ OverwritesAt fields env m'.store s))
    (load : ∀ t o (m' : Machine), Q t o m'.store → FieldReads prog n env t o m')
    (single : ∀ t o (s : Array Value), Q t o s → o.held = o) (frame : F m.store) :
    Executes (evalCall prog (n + 1) env (.call S args) [] [] [] false) m
      (fun r s => (∃ v, r = .value v ∧ WholeValue prog (.struct S) v) ∧ OverwritesAt fields env m.store s) := by
  have turns : calleeTurns S = ([], S) := by simp [calleeTurns, ordinary.turns]
  have temps : callTemps (.call S args) [] = ⟨[], []⟩ := rfl
  have lateNone (backs : Bool) : lateDrops backs [] = ([], []) := by cases backs <;> rfl
  have untupled : isTupleName sd.name = false := by
    obtain ⟨decl, mem, same⟩ := findStruct_some found.found
    rw [same]; exact structs.untupled decl mem
  have each' : ∀ a t, (a, t) ∈ args.zip (sd.fields.map (·.2)) → ∀ m' : Machine, F m'.store →
      Executes (if isOptionalName sd.name = true then Operand.held <$> evalOperand prog n env a else evalOperand prog n env a) m'
        (fun o s => Q t o s ∧ OverwritesAt fields env m'.store s) := by
    intro a t mem m' f
    split
    · rw [map_eq_pure_bind]
      exact (each a t mem m' f).bind fun o s ⟨q, grown⟩ => Executes.pure ⟨by rw [single t o _ q]; exact q, grown⟩
    · exact each a t mem m' f
  rw [evalCall]
  simp only [temps, List.filter_nil, lateNone, callEnds, turns, ordinary.struct, found.found, constructWith, noInit, fieldwiseValue_operand bare,
    fieldsMoved_plain structs, untupled, Bool.false_and, bind_pure, Bool.false_eq_true, ite_false, bind_assoc, pure_bind]
  apply Executes.nested 1
  refine (fieldwiseRun (destroy prog n) (loadGetter prog n env) found len keepF keepQ each' load frame).bind
    fun v s held => ?_
  have drop := dropEmptyRead prog n env s
  have done : ReadOnly (Interp.finishCall (destroy prog n) (dropAll prog n env) [] [] false ⟨[], []⟩ [] 0 []
      (pure v) []) s () := by
    unfold Interp.finishCall
    exact drop.bind (drop.bind (ReadOnly.pure () s))
  exact (drop.bind (done.bind (drop.bind (ReadOnly.pure (Result.value v) s)))).executes.weaken
    fun r store ⟨eq, same⟩ => ⟨⟨v, eq, held.1⟩, same ▸ held.2⟩
/-- A call used as a result gives the result of the call step. -/
theorem constructResult {prog : Program} {n : Nat} {env : Env} {S : Name} {args : List Expr}
    {m : Machine} {post : Result → Array Value → Prop}
    (run : Executes (evalCall prog n env (.call S args) [] [] [] false) m post) :
    Executes (evalResult prog (n + 1) env (.call S args)) m post := by
  simp only [evalResult]
  exact run.nested 1

/-- If a call returns a value and is no late getter or element, that value
supplies the operand immediately. This includes both forms of construction. -/
theorem constructOperand {prog : Program} {n : Nat} {env : Env} {S : Name} {args : List Expr}
    {m : Machine} {P : Value → Prop} {Q : Array Value → Prop}
    (late : Interp.lateCall prog (.call S args) = none) (element : Interp.lateElem prog env (.call S args) = none)
    (run : Executes (evalResult prog n env (.call S args)) m (fun r s => (∃ v, r = .value v ∧ P v) ∧ Q s)) :
    Executes (evalOperand prog (n + 1) env (.call S args)) m (fun o s => (∃ v, o = .val v ∧ P v) ∧ Q s) := by
  rw [operandNow n (by simp) (by simp) (by simp) (by simp) late element]
  refine Executes.nested 1 (run.bind fun r s ⟨⟨v, hv, pv⟩, qs⟩ => ?_)
  subst hv
  exact Executes.pure ⟨⟨v, rfl, pv⟩, qs⟩

/-- A construction passed to a `read` parameter of a struct type that is
not used by value is evaluated into a temporary of its own: a new cell at
the end of the store that the construction leaves, which holds its value,
passed to the parameter. -/
theorem prepareConstruct {prog : Program} {env : Env} {locate : Place → EvalM Ref} {operand : Expr → EvalM Operand}
    {result copyResult : Expr → EvalM Result} {prm : Param} {f : Name} {args : List Expr} {m : Machine}
    {P : Value → Prop} {Q : Array Value → Prop} (conv : prm.conv = .read)
    (byRef : passedByValue prog prm = false) (late : lateOperand prog env (.call f args) = false)
    (temp : lateTemp prog env (.call f args) = none)
    (run : Executes (result (.call f args)) m (fun r s => (∃ v, r = .value v ∧ P v) ∧ Q s)) :
    Executes (prepareArg prog env locate operand result copyResult prm (.call f args)) m
      (fun p s => ∃ s0 v, Q s0 ∧ P v ∧ p = .arg (.temp ⟨s0.size, []⟩) ∧ s = s0.push v) := by
  unfold prepareArg
  simp only [Param.viewsLiteral, conv, Expr.asTransfer, late, temp, Bool.false_eq_true, ite_false]
  refine run.bind fun r s ⟨⟨v, hv, pv⟩, qs⟩ => ?_
  subst hv
  simp only [byRef, Bool.false_eq_true, ite_false]
  exact (allocRoot v s).bind fun r store ⟨hr, hs⟩ => Executes.pure ⟨s.store, v, qs, pv, by rw [hr], hs⟩

end MojoGrimoire.Soundness
