import MojoGrimoireProofs.Soundness.Ended.Blocks
import MojoGrimoireProofs.Soundness.Ended.Construct
import MojoGrimoire.Elab.Source

/-!
A program that passes the check runs as it does without its ends (`run_alike`).
-/

namespace MojoGrimoire.Soundness.Ended

open MojoGrimoire.Core MojoGrimoire.Interp MojoGrimoire.Check MojoGrimoire.Elab

variable {q : Program}

theorem noCopies (good : Ended.program q = true) : NoCopies q := by
  simp only [Ended.program, Bool.and_eq_true, Bool.not_eq_true'] at good
  exact ⟨good.1.2, good.2⟩

/-- All that the proof shows of the evaluators with the budget `n`. -/
structure AllOk (q : Program) (n : Nat) : Prop where
  expr : ExprOk q n
  logic : LogicOk q n
  result : ResultOk q n
  operand : OperandOk q n
  literal : LiteralOk q n
  made : MadeOk q n
  call : CallOk q n
  function : FunOk q n
  init : InitOk q n
  block : BlockOk q n

theorem allOk (good : Ended.program q = true) : ∀ n, AllOk q n := by
  have := noCopies good
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero =>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro env h h' e s S t T st st' _ _ _
        exact Sim.fuel
      · intro env h h' op a b pre post s S t T _ _ _ _
        exact Sim.fuel
      · intro env h h' e s S t T d D st st' _ _ _ _
        exact Sim.fuel
      · intro env h h' e l s S t T _ _ _
        exact Sim.fuel
      · exact literalStep fun _ _ _ => Sim.fuel
      · intro env h h' c p e s S t T st st' _ _ _ _
        exact Sim.fuel
      · intro env h h' e pre early post s S t T d D _ _ _
        exact Sim.fuel
      · intro env h fd ms as s S t T fin fin' raised raised' Q k _ _ _ _ _ _ _
        exact Sim.fuel
      · intro env h₀ h sd fd ms p v₀ as a A s S t T fin fin' raised raised' Q _ _ _ _ _ _ _ _ _ _ _ _ _
        exact Sim.fuel
      · intro κ env h b a s S t T _ _ _ _ _
        exact Sim.fuel
    | succ n =>
      have p := ih n (Nat.lt_succ_self n)
      have all : ∀ m ≤ n, AllOk q m := fun m hm => ih m (Nat.lt_succ_of_le hm)
      have exprs : ∀ m ≤ n, ExprOk q m := fun m hm => (all m hm).expr
      have operand : OperandOk q (n + 1) := operandStep exprs p.result
      exact ⟨exprStep (fun m hm => ⟨(all m hm).expr, (all m hm).logic⟩) p.result p.operand p.literal,
        logicStep exprs fun m hm => (all m (Nat.le_of_lt hm)).result,
        resultStep exprs p.logic p.call, operand, literalStep operand,
        madeStep good (fun m hm => ⟨(all m (Nat.le_of_lt hm)).expr, (all m (Nat.le_of_lt hm)).result, (all m (Nat.le_of_lt hm)).operand,
          (all m (Nat.le_of_lt hm)).made⟩) fun m hm => (all m (Nat.le_of_lt hm)).init,
        callStep good (fun m hm => ⟨(all m hm).expr, (all m hm).result, (all m hm).operand, (all m hm).made⟩) p.function,
        funStep (fun m hm => (all m (Nat.le_of_lt hm)).block), initStep fun m hm => (all m (Nat.le_of_lt hm)).block,
        blockStep fun m hm => ⟨(all m hm).expr, (all m hm).logic, (all m hm).result, (all m hm).operand, (all m hm).made, (all m hm).block⟩⟩

/-- No memory has an address where a program starts. -/
theorem quiet_start (structs : List StructDecl) (decorators : List (Name × List Decorator)) :
    Unaddressed (.ofStructs structs decorators) := ⟨rfl, fun _ => by simp [AddressBook.ofStructs], rfl, fun _ _ _ => by simp [AddressBook.ofStructs]⟩

/-- How the run of a program with its ends compares with that of the program without them: the first runs out of its
budget, or the second is stuck, or they end alike. -/
inductive Alike : Outcome × System → Outcome × System → Prop
  | budget {out : List String} {y : System} {r : Outcome × System} : Alike (.failed .outOfFuel out, y) r
  | stuck {r : Outcome × System} {w : String} {out : List String} {y : System} : Alike r (.failed (.stuck w) out, y)
  | same {r : Outcome × System} : Alike r r

/-- What C still keeps of its output where a run ends. -/
def kept (s : System) : List String :=
  let last := (String.fromUTF8? s.foreign.output).getD ""
  if last.isEmpty then [] else [last]

/-- The outcome of a run that ends so. -/
def ended (parts : List String → List String) (r : Except Signal Result × Machine) : Outcome × System :=
  (runMainIn.outcome r.1 (parts (r.2.output.toList ++ kept (r.2.system.getD {}))), r.2.system.getD {})

/-- A program that passes the check runs as it does without its ends, once the program without them has
fuel and depth enough. When it starts, the C library has no function to call at the end. -/
theorem run_alike (good : Ended.program q = true) (n d : Nat) (system : System) (fresh : system.foreign.atEnd = []) (parts : List String → List String) :
    ∃ K, ∀ N D, K ≤ N → K ≤ D → Alike (runMainIn q system n d parts) (runMainIn (stripProgram q) system N D parts) := by
  have := noCopies good
  simp only [runMainIn, Program.indexed_eq]
  rw [strip_findFun]
  cases k : findFun q "main" with
  | none => exact ⟨0, fun _ _ _ _ => .same⟩
  | some fd =>
    have good' := good
    simp only [Ended.program, Bool.and_eq_true, List.all_eq_true] at good'
    have none : fd.params = [] := by simpa [k] using good'.1.1.2
    have fine := good'.1.1.1.1 fd (findFun_mem (by simp [calleeTurns]) k)
    let s : St := ⟨#[], #[], some system, _, quiet_start q.structs q.decorators, fresh⟩
    let S : St := ⟨#[], #[], some system, _, quiet_start (stripProgram q).structs (stripProgram q).decorators, fresh⟩
    have g : Good s S := ⟨rfl, rfl, rfl, by intro l v e; simp [s] at e, by intro l v e; simp [S] at e⟩
    let t : Thunk (List Name) := Thunk.mk fun _ => trivialStructs q.structs
    let T : Thunk (List Name) := Thunk.mk fun _ => trivialStructs (stripProgram q).structs
    obtain ⟨K, sim⟩ := (allOk good n).function (t := t) (T := T)
      (fin := fun _ _ => pure ()) (fin' := fun _ _ _ => pure ())
      (raised := fun _ => pure ()) (raised' := fun _ _ => pure ()) (Q := fun r r' s' S' => True) fine (none ▸ Given.nil (k := 0))
      (by simp) .nil g (.nil)
      (fun w s' S' _ g _ => .pure g trivial) d
    refine ⟨K, fun N D hN hD => ?_⟩
    simp only [Option.map_some]
    change Alike (ended parts (runMainIn.runs n d q fd n system #[]))
      (ended parts (runMainIn.runs N D (stripProgram q) (stripFun fd) N system #[]))
    have alone {q : Program} {n d : Nat} {fd : FunDecl} {m : Machine} {p : Except Signal Result × Machine}
        (start : m = ⟨#[], #[], d, Thunk.mk fun _ => trivialStructs q.structs, Option.none, [], some system, .ofStructs q.structs q.decorators, {}⟩)
        (e : (callFun q n fd []).solo m = p) (ends : (∃ r, p.1 = .ok r ∧ NothingLeft p.2.system) ∨ ∃ e, p.1 = .error e ∧ Hard e) :
        runMainIn.runs n d q fd n system #[] = p := by
      subst start
      have whole : p.1 ≠ .error (.error (.exited 0)) ∧ p.1 ≠ .error .restarted ∧ finishRun q n (n + 1) p = p := by
        rcases ends with ⟨r, ok, left⟩ | ⟨e, err, hard⟩
        · exact ⟨by rw [ok]; nofun, by rw [ok]; nofun, finishRun_none _ _ _ _ left⟩
        · refine ⟨by rw [err]; rintro ⟨⟩; exact hard, by rw [err]; rintro ⟨⟩; exact hard, finishRun_broken _ _ _ ?_⟩
          rw [err]
          cases e with
          | error e => cases e <;> first | rfl | exact hard.elim
          | outside => rfl
          | _ => exact hard.elim
      exact runMainIn.runs_once (by rw [runThreads_solo rfl rfl rfl (by rw [e]; exact whole.1), e]; exact whole.2.2) whole.2.1
    generalize e₀ : (callFun q n fd []).solo (s.at t d) = p at sim
    cases sim with
    | fuel =>
      have run := alone rfl e₀
      rw [run (.inr ⟨_, rfl, trivial⟩)]
      exact .budget
    | stuck h =>
      obtain ⟨w, M, e⟩ := h N D hN hD
      have run := alone rfl e
      rw [run (.inr ⟨_, rfl, trivial⟩)]
      exact .stuck
    | ok g _ h =>
      have run := alone rfl e₀
      have run' := alone rfl (h N D hN hD)
      rw [run (.inl ⟨_, rfl, St.noneLeft _⟩), run' (.inl ⟨_, rfl, St.noneLeft _⟩)]
      simp only [ended, St.at, runMainIn.outcome, g.output, g.system]; exact .same
    | returned _ k => exact k.elim
    | @hard e _ k h =>
      obtain ⟨M, e', o, y⟩ := h N D hN hD
      have run := alone rfl e₀
      have run' := alone rfl e'
      rw [run (.inr ⟨_, rfl, k⟩), run' (.inr ⟨_, rfl, k⟩)]
      cases e <;> first | exact k.elim | (simp only [ended, runMainIn.outcome, o, y]; exact .same)

/-- The elaboration of a program of the source, if it passes the check, runs as the program does
as it was written, once that has fuel and depth enough. -/
theorem elaborated_alike (p : SourceProgram) (good : Ended.program (elaborateSource p).core = true) (n d : Nat)
    (system : System) (fresh : system.foreign.atEnd = []) (parts : List String → List String) :
    ∃ K, ∀ N D, K ≤ N → K ≤ D →
      Alike (runMainIn (elaborateSource p).core system n d parts) (runMainIn p.core system N D parts) := by
  have := run_alike good n d system fresh parts
  rwa [stripProgram_elaborateSource] at this

end MojoGrimoire.Soundness.Ended
