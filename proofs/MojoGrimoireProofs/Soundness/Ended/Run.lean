import MojoGrimoireProofs.Soundness.Ended.Blocks
import MojoGrimoire.Elab.Source

/-!
A program that passes the check runs as it does without its ends (`run_alike`).
-/

namespace MojoGrimoire.Soundness.Ended

open MojoGrimoire.Core MojoGrimoire.Interp MojoGrimoire.Check MojoGrimoire.Elab

variable {q : Program}

/-- All that the proof shows of the evaluators with the budget `n`. -/
structure AllOk (q : Program) (n : Nat) : Prop where
  expr : ExprOk q n
  logic : LogicOk q n
  result : ResultOk q n
  operand : OperandOk q n
  call : CallOk q n
  function : FunOk q n
  block : BlockOk q n

theorem allOk (good : Ended.program q = true) : ∀ n, AllOk q n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero =>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro N _ env h h' e s S t T st st' _ _ _
        exact Sim.fuel
      · intro N _ env h h' op a b pre post s S t T _ _ _ _
        exact Sim.fuel
      · intro N _ env h h' e s S t T d st st' _ _ _
        exact Sim.fuel
      · intro N _ env h h' e l s S t T _ _ _
        exact Sim.fuel
      · intro N _ env h h' f args pre early post s S t T d _ _ _
        exact Sim.fuel
      · intro N _ env h fd ms as s S t T fin fin' raised raised' Q _ _ _ _ _ _ _
        exact Sim.fuel
      · intro N _ κ env h b a s S t T _ _ _ _ _
        exact Sim.fuel
    | succ n =>
      have p := ih n (Nat.lt_succ_self n)
      have all : ∀ m ≤ n, AllOk q m := fun m hm => ih m (Nat.lt_succ_of_le hm)
      exact ⟨exprStep (fun m hm => ⟨(all m hm).expr, (all m hm).logic⟩) p.result p.operand, logicStep p.expr p.operand,
        resultStep p.expr p.logic p.call, operandStep p.result, callStep good (fun m hm => ⟨(all m hm).result,
          (all m hm).operand⟩) p.function,
        funStep fun m hm => (all m (Nat.le_of_lt hm)).block,
        blockStep fun m hm => ⟨(all m hm).expr, (all m hm).logic, (all m hm).result, (all m hm).operand, (all m hm).block⟩⟩

/-- How the run of a program with its ends compares with that of the program without them: the first runs out of its
budget, or the second is stuck, or they end alike. -/
inductive Alike : Outcome × System → Outcome × System → Prop
  | budget {out : List String} {y : System} {r : Outcome × System} : Alike (.failed .outOfFuel out, y) r
  | stuck {r : Outcome × System} {w : String} {out : List String} {y : System} : Alike r (.failed (.stuck w) out, y)
  | same {r : Outcome × System} : Alike r r

/-- The outcome of a run that ends so. -/
def ended (parts : List String → List String) (r : Except Signal Result × Machine) : Outcome × System :=
  (runMainIn.outcome r.1 (parts r.2.output.toList), r.2.system.getD {})

/-- A program that passes the check runs as it does without its ends, which needs at most eight times its budget. -/
theorem run_alike (good : Ended.program q = true) {n N d D : Nat} (hN : 8 * n ≤ N) (hD : 8 * d ≤ D) (system : System)
    (parts : List String → List String) : Alike (runMainIn q system n d parts) (runMainIn (stripProgram q) system N D parts) := by
  unfold runMainIn
  rw [strip_findFun]
  cases k : findFun q "main" with
  | none => exact .same
  | some fd =>
    simp only [Ended.program, Bool.and_eq_true, List.all_eq_true] at good
    have none : fd.params = [] := by simpa [k] using good.2
    have fine := good.1 fd (findFun_mem (by simp [calleeTurns]) k)
    let s : St := ⟨#[], #[], some system⟩
    have g : Good s s := ⟨rfl, rfl, rfl, by intro l v e; simp [s] at e, by intro l v e; simp [s] at e⟩
    let t : Thunk (List Name) := Thunk.mk fun _ => trivialStructs q.structs
    let T : Thunk (List Name) := Thunk.mk fun _ => trivialStructs (stripProgram q).structs
    have sim := (allOk (by simp only [Ended.program, Bool.and_eq_true, List.all_eq_true]; exact good) n).function hN (t := t) (T := T)
      (fin := fun _ _ => pure ()) (fin' := fun _ _ => pure ())
      (raised := fun _ => pure ()) (raised' := fun _ => pure ()) (Q := fun r r' s' S' => True) fine (none ▸ Given.nil)
      (by simp) .nil g (.nil)
      (fun w s' S' _ g _ => .pure g trivial) d D hD
    simp only [Option.map_some]
    change Alike (ended parts ((callFun q n fd []).run (s.at t d)))
      (ended parts ((callFun (stripProgram q) N (stripFun fd) []).run (s.at T D)))
    generalize (callFun q n fd []).run (s.at t d) = p at sim ⊢
    generalize (callFun (stripProgram q) N (stripFun fd) []).run (s.at T D) = p' at sim ⊢
    cases sim with
    | fuel => exact .budget
    | stuck => exact .stuck
    | ok g _ => simp only [ended, St.at, runMainIn.outcome, g.output, g.system]; exact .same
    | returned g k => exact k.elim
    | @hard e _ _ k o y => cases e <;> first | exact k.elim | (simp only [ended, runMainIn.outcome, o, y]; exact .same)

/-- The elaboration of a program of the source, if it passes the check, runs as the program does
as it was written. -/
theorem elaborated_alike (p : SourceProgram) (good : Ended.program (elaborateSource p).core = true) {n N d D : Nat} (hN : 8 * n ≤ N)
    (hD : 8 * d ≤ D) (system : System) (parts : List String → List String) :
    Alike (runMainIn (elaborateSource p).core system n d parts) (runMainIn p.core system N D parts) := by
  have := run_alike good hN hD system parts
  rwa [stripProgram_elaborateSource] at this

end MojoGrimoire.Soundness.Ended
