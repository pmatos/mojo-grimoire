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

/-- A call used as a result gives the result of the call step. -/
theorem constructResult {prog : Program} {n : Nat} {env : Env} {S : Name} {args : List Expr}
    {m : Machine} {post : Result → Array Value → Prop}
    (run : Executes (evalCall prog n env (.call S args) [] [] [] false) m post) :
    Executes (evalResult prog (n + 1) env (.call S args)) m post := by
  simp only [evalResult]
  exact run.nested 1

end MojoGrimoire.Soundness
