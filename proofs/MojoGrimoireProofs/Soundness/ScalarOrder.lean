import MojoGrimoireProofs.Soundness.Runs
import MojoGrimoireProofs.Soundness.LoadFirst
import MojoGrimoireProofs.Soundness.ScalarArgs

/-!
The order in which operands and arguments are evaluated and read, stated
over the machines that the runs of an operation's parts leave: the store
and the lines printed. A variable operand is located, not read
(`operandVar`); an operand that is no place and is not a subscript read
late is evaluated at once, the calls in it with their effects
(`operandNow`), which, when no call in it runs code of a struct, is
every operand that is no place.
An arithmetic or comparison operator evaluates its left operand, then its
right one from the machine the left one leaves, and reads both from the
machine the right one leaves. `and` and `or` read their left operand
once it is evaluated, before the right one runs, which runs only when
the left one does not decide. A call evaluates its arguments left to
right, each from the machine the one before it leaves, reads them from
the machine the last one leaves, and runs the function from there.
`print` evaluates its arguments left to right, each from the machine the
one before it leaves, reads them all from the machine the last one
leaves, and writes its line there, after every line its arguments wrote.
The reads change nothing, so the order among them does not show.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- An operand that a read gives, with no change, as `operandValue`
says: a scalar value, or a part of a cell, a field or an element, that
holds a scalar. -/
def Loads (store : Array Value) (o : Operand) : Prop :=
  ∃ t, OperandAt store t o ∧ (t = .int ∨ t = .bool)

/-- What `and` or `or` does once its left operand is read as the scalar
`v`, from the cell `r` when it is located: when the operand's truth
decides, it gives `v`, read again from its cell, and changes nothing;
otherwise it evaluates the right operand. -/
theorem logicTail {prog : Program} {env : Env} {s : Machine} {t : Ty} {v : Value} {isOr : Bool}
    {b : Expr} {n : Nat} {post : Value → Machine → Prop} (hv : ScalarValue t v) (r : Option Ref)
    (read : ∀ ref, r = some ref → ReadOnly (readRef ref) s v)
    (decided : truthOf v = some isOr → post v s)
    (right : truthOf v = some (!isOr) → RunsAs (evalExpr prog n env b) s post) :
    RunsAs (do
      let decides := (← asTruth v) == isOr
      if decides then
        let w ← match r with
          | some ref => do
            let w ← readRef ref
            dropAll prog n env []
            pure w
          | none => do dropAll prog n env []; pure v
        dropAll prog n env []
        pure w
      else do
        dropAll prog n env []
        evalExpr prog n env b) s post := by
  have drop := dropEmptyRead prog n env s
  obtain ⟨c, truth⟩ : ∃ c, truthOf v = some c := by cases hv <;> exact ⟨_, rfl⟩
  have asTruth_v : asTruth v = pure c := by simp [asTruth, truth]
  rw [asTruth_v]
  simp only [pure_bind]
  split
  · rename_i same
    have eq : c = isOr := by simpa using same
    have finish : ReadOnly (do
        dropAll prog n env []
        dropAll prog n env []
        pure v) s v := drop.bind (drop.bind (ReadOnly.pure v s))
    have done := decided (eq ▸ truth)
    cases r with
    | none => exact finish.runs.weaken fun _ _ ⟨e1, e2⟩ => e1 ▸ e2 ▸ done
    | some ref =>
      exact ((read ref rfl).bind finish).runs.weaken fun _ _ ⟨e1, e2⟩ => e1 ▸ e2 ▸ done
  · rename_i differ
    have eq : c = !isOr := by cases c <;> cases isOr <;> simp_all
    exact drop.bindRuns (right (eq ▸ truth))

/-- The order of `and`, or of `or` when `isOr`: the left operand is
evaluated from the machine `m`, and read, with no change, from the
machine it leaves. When its truth decides, the operation gives it;
otherwise the right operand runs from that machine. -/
theorem logicOrder {prog : Program} {env : Env} {a b : Expr} {n : Nat} {m : Machine} {isOr : Bool}
    {Pa : Operand → Machine → Prop} {post : Value → Machine → Prop}
    (noCopy : copiedTest prog a = none)
    (left : RunsAs (evalOperand prog n env a) m Pa)
    (loads : ∀ oa s, Pa oa s → Loads s.store oa)
    (decided : ∀ oa s, Pa oa s → truthOf (operandValue s.store oa) = some isOr →
      post (operandValue s.store oa) s)
    (right : ∀ oa s, Pa oa s → truthOf (operandValue s.store oa) = some (!isOr) →
      RunsAs (evalExpr prog n env b) s post) :
    RunsAs (evalLogic prog (n + 1) env isOr a b [] []) m post := by
  rw [evalLogic]
  apply RunsAs.nested 2
  unfold logicWith
  rw [noCopy]
  apply left.bind
  intro oa s ha
  obtain ⟨t, typed, scalar⟩ := loads oa s ha
  have done := decided oa s ha
  have later := right oa s ha
  cases typed with
  | val type =>
    cases type.scalar scalar with
    | int => simp only [pure_bind]; exact logicTail (.int _) none (by simp) done later
    | intLit => simp only [pure_bind]; exact logicTail (.intLit _) none (by simp) done later
    | bool => simp only [pure_bind]; exact logicTail (.bool _) none (by simp) done later
  | loc slot part type =>
    have get := readPart (m := s) (r := ⟨_, _⟩) slot part type
    simp only [operandValue, slot, part, Option.bind_some, Option.getD_some] at done later
    cases type with
    | int => exact get.bindRuns (logicTail (.int _) (some _) (by rintro _ ⟨⟩; exact get) done later)
    | intLit => exact get.bindRuns (logicTail (.intLit _) (some _) (by rintro _ ⟨⟩; exact get) done later)
    | bool => exact get.bindRuns (logicTail (.bool _) (some _) (by rintro _ ⟨⟩; exact get) done later)

/-- An evaluated argument that a read gives, with no change, as
`pendingValue` says: a copy or a load of an operand that loads, a value,
or a cell passed by reference. -/
def PendingLoads (store : Array Value) : Pending → Prop
  | .copy o | .load o => Loads store o
  | .arg _ => True
  | _ => False

/-- One argument of `print`, evaluated by `operand`: a string literal is
kept as it is, and any other expression is evaluated into an operand,
not read. -/
def printPart (operand : Expr → EvalM Operand) : Expr → EvalM (Sum String Operand)
  | .str t => pure (.inl t)
  | a => do pure (.inr (← operand a))

/-- An argument of `print` that is no string literal is evaluated into an
operand. -/
theorem printPart_operand (operand : Expr → EvalM Operand) {a : Expr} (notStr : ∀ t, a ≠ .str t) :
    printPart operand a = (do pure (.inr (← operand a))) := by
  cases a <;> first | exact absurd rfl (notStr _) | rfl

/-- An evaluated argument of `print` that a read gives, with no change: a
string literal, or an operand of some type. -/
def PartLoads (store : Array Value) : Sum String Operand → Prop
  | .inl _ => True
  | .inr o => ∃ t, OperandAt store t o

/-- The text that `print` writes of an evaluated argument, read from
`store`. -/
def partText (store : Array Value) : Sum String Operand → String
  | .inl t => t
  | .inr o => (operandValue store o).narrow.show

/-- The order of `print`'s arguments: the first is evaluated, without
being read, from the machine `m`, and the others, left to right, from
the machine it leaves. -/
theorem partsOrder {operand : Expr → EvalM Operand} {a : Expr} {rest : List Expr} {m : Machine}
    {P : Sum String Operand → Machine → Prop} {post : List (Sum String Operand) → Machine → Prop}
    (first : RunsAs (printPart operand a) m P)
    (later : ∀ x s, P x s → RunsAs (rest.mapM (printPart operand)) s fun xs => post (x :: xs)) :
    RunsAs ((a :: rest).mapM (printPart operand)) m post := by
  rw [List.mapM_cons]
  exact first.bind fun x s h => (later x s h).bind fun _ _ h' => RunsAs.pure h'

/-- Once every argument of `print` is evaluated, the evaluated arguments
are given in order, and nothing changes. -/
theorem partsDone {operand : Expr → EvalM Operand} {m : Machine}
    {post : List (Sum String Operand) → Machine → Prop} (h : post [] m) :
    RunsAs (([] : List Expr).mapM (printPart operand)) m post :=
  RunsAs.pure h

end MojoGrimoire.Soundness
