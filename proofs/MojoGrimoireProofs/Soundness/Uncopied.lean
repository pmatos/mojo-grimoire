import MojoGrimoireProofs.Check.OperatorNames
import MojoGrimoireProofs.Soundness.ScalarTyping
import MojoGrimoireProofs.Soundness.StructOperands

/-!
An argument that is a value `T(copy=x)` makes gives its parameter `x` itself
(`MojoGrimoire.Interp.argumentOf`). No expression of the fragments is one, so
a call takes each of its arguments as the program writes it.
-/

namespace MojoGrimoire.Soundness

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- No value that `T(copy=x)` makes, and no list literal that could hold one. -/
def Uncopied (a : Expr) : Prop :=
  a.copied? = none ∧ (∀ t es, a ≠ .list t es) ∧ ∀ t es p e d, a ≠ .withDrops (.list t es) p e d

theorem Uncopied.place (p : Place) : Uncopied (.place p) := ⟨rfl, nofun, nofun⟩

theorem Uncopied.call {f : Name} (other : isCopyMaker f = false) (args : List Expr) : Uncopied (.call f args) :=
  ⟨uncopied_call other args, nofun, nofun⟩

/-- A call with ends around it is what the call is. -/
theorem Uncopied.ends {f : Name} (other : isCopyMaker f = false) (args : List Expr) (pre early post : List Place) :
    Uncopied (.withDrops (.call f args) pre early post) :=
  ⟨by rw [Expr.copied?]; exact uncopied_call other args, nofun, nofun⟩

theorem Uncopied.argument {a : Expr} (h : Uncopied a) (prog : Program) (env : Env) : argumentOf prog env a = a := by
  simp [argumentOf, h.1]

theorem Uncopied.evaluated {a : Expr} (h : Uncopied a) (prog : Program) (n : Nat) (env : Env) :
    (evaluators prog n env).argument a = a := by
  cases n with
  | zero => simp only [evaluators, Evaluators.outOfFuel, id]
  | succ n => simp only [evaluators, h.argument]

theorem Uncopied.held {a : Expr} (h : Uncopied a) (prog : Program) (n : Nat) (env : Env) :
    heldArgument (evaluators prog n env).argument a = a := by
  unfold heldArgument
  split
  · exact absurd rfl (h.2.1 _ _)
  · exact absurd rfl (h.2.2 _ _ _ _ _)
  · exact h.evaluated prog n env

theorem uncopied_args {args : List Expr} (h : ∀ a ∈ args, Uncopied a) (prog : Program) (n : Nat) (env : Env) :
    args.map (evaluators prog n env).argument = args :=
  (List.map_congr_left fun a mem => (h a mem).evaluated prog n env).trans (List.map_id _)

/-- The operands of a new struct depend only on what each argument gives. -/
theorem fieldwiseValue_same {prog : Program} {env : Env} {sd : StructDecl} {operand operand' : Expr → EvalM Operand}
    {load : Ty → Operand → EvalM Value} {destroy : Value → EvalM Unit} {args : List Expr} {call : GetterCall} {turns : List Nat}
    (same : ∀ a ∈ args, operand a = operand' a) :
    fieldwiseValue prog env sd operand load destroy args call turns = fieldwiseValue prog env sd operand' load destroy args call turns := by
  have go : ∀ (es : List Expr) (made : List (Operand × Expr)), (∀ a ∈ es, operand a = operand' a) →
      operandsReleasing.go env operand es made = operandsReleasing.go env operand' es made := by
    intro es
    induction es with
    | nil => intro _ _; rfl
    | cons e es ih =>
      intro made all
      simp only [operandsReleasing.go, all e (.head _), fun o => ih ((o, e) :: made) fun a mem => all a (.tail _ mem)]
  unfold fieldwiseValue operandsReleasing
  rw [go args [] same]

/-- Without fuel no operand is evaluated, and it does not matter whose temporaries an error would end: the
variables of `evaluators` stand for those of the call. -/
theorem fieldwiseValue_evaluators {prog : Program} {n : Nat} {env : Env} {sd : StructDecl} {operand operand' : Expr → EvalM Operand}
    {load : Ty → Operand → EvalM Value} {destroy : Value → EvalM Unit} {args : List Expr} {call : GetterCall} {turns : List Nat}
    (same : ∀ a ∈ args, operand a = operand' a) (out : n = 0 → ∀ a ∈ args, operand' a = fail .outOfFuel) :
    fieldwiseValue prog (evaluators prog n env).env sd operand load destroy args call turns =
      fieldwiseValue prog env sd operand' load destroy args call turns := by
  rw [fieldwiseValue_same same]
  cases n with
  | succ n => simp only [evaluators]
  | zero =>
    have fails (env : Env) (made : List (Operand × Expr)) (a : Expr) (rest : List Expr) (out : operand' a = fail .outOfFuel) :
        operandsReleasing.go env operand' (a :: rest) made = fail .outOfFuel := by
      simp only [operandsReleasing.go, out]
      rfl
    unfold fieldwiseValue operandsReleasing
    cases args with
    | nil => rfl
    | cons a rest => rw [fails _ _ _ _ (out rfl a (.head _)), fails _ _ _ _ (out rfl a (.head _))]

/-- A new struct that is no tuple takes its arguments as the program writes them. -/
theorem fieldwiseValue_operand {prog : Program} {sd : StructDecl} {n : Nat} {env : Env}
    {load : Ty → Operand → EvalM Value} {destroy : Value → EvalM Unit} {args : List Expr} {call : GetterCall} {turns : List Nat}
    (bare : ∀ a ∈ args, Uncopied a) :
    fieldwiseValue prog (evaluators prog n env).env sd (fun e => if isOptionalName sd.name = true then
          Operand.held <$> evalOperand prog n env (heldArgument (evaluators prog n env).argument e)
        else evalOperand prog n env ((evaluators prog n env).argument e)) load destroy args call turns =
      fieldwiseValue prog env sd (fun e => if isOptionalName sd.name = true then Operand.held <$> evalOperand prog n env e
        else evalOperand prog n env e) load destroy args call turns :=
  fieldwiseValue_evaluators (fun a mem => by simp only [(bare a mem).held, (bare a mem).evaluated]) fun none a _ => by
    subst none
    simp only [evalOperand]
    split <;> rfl

/-- No expression that the fragments type is a value that `T(copy=x)` makes. -/
theorem ScalarTypedAs.uncopied {prog : Program} {strict : Prop} {vars : List VarState} {a : Expr} {t : Ty}
    (typed : ScalarTypedAs prog strict vars a t) : Uncopied a := by
  cases typed with
  | call callee => exact .call callee.ordinary.maker _
  | len | lenList => exact .call len_ordinary.maker _
  | print => exact .call print_ordinary.maker _
  | construct _ cons | initializer _ cons => exact .call (constructs_ordinary cons).maker _
  | _ => exact ⟨rfl, nofun, nofun⟩

/-- Every element of a list has its partner in one of the same length. -/
theorem zip_partner {α β : Type} {xs : List α} {ys : List β} (len : xs.length = ys.length) {x : α} (mem : x ∈ xs) :
    ∃ y, (x, y) ∈ xs.zip ys := by
  obtain ⟨i, lt, rfl⟩ := List.getElem_of_mem mem
  exact ⟨ys[i]'(len ▸ lt), List.mem_iff_getElem.mpr ⟨i, by simp [← len, lt], by simp⟩⟩

end MojoGrimoire.Soundness
