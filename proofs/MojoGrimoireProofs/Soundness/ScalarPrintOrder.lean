import MojoGrimoireProofs.Soundness.PrintItems
import MojoGrimoireProofs.Soundness.ScalarOrder
import MojoGrimoireProofs.Soundness.Ended.PrintLine

/-!
The order in which `print` evaluates and reads its arguments, stated over
the machines that they leave, as `MojoGrimoireProofs.Soundness.ScalarOrder`
states that of the other operations.
`print` evaluates its arguments left to right, each from the machine the
one before it leaves, reads them all from the machine the last one
leaves, and writes its line there, after every line its arguments wrote.
A long line is written in parts, which join to it.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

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

/-- Arguments that are typed expressions name no function first. -/
theorem firstArg_typed {prog : Program} {strict : Prop} {vars : List VarState} {args : List Expr} {types : List Ty}
    (arity : types.length = args.length)
    (typed : ∀ a t, (a, t) ∈ args.zip types → ScalarTypedAs prog strict vars a t) :
    ∀ f rest, args ≠ .funRef f :: rest := by
  intro f rest eq
  subst eq
  cases types with
  | nil => simp at arity
  | cons t ts => cases typed _ _ (.head _)

/-- A scalar, or `None`, writes its text and dies with no call. -/
theorem ValueOf.written {t : Ty} {v : Value} (h : ValueOf t v) (call : GetterCall) :
    shownList v = pure v ∧ Ended.Writes v.narrow ∧ destroyWith call v.narrow = pure () := by
  rcases h with ⟨rfl, -⟩ | h
  · simp [shownList, Value.narrow, Ended.Writes, Ended.Flat, destroyWith]
  · cases h <;> simp [shownList, Value.narrow, Ended.Writes, Ended.Flat, destroyWith]

/-- What `print` keeps of an evaluated argument once it is read from
`store`: its text or its value, and whether the value, a temporary, dies
once it is written. -/
def partRead (store : Array Value) : Sum String Operand → Written
  | .inl t => .inl t
  | .inr (.loc r) => .inr ((operandValue store (.loc r)).narrow, none)
  | .inr o => .inr ((operandValue store o).narrow, some false)

/-- The value that `print` keeps of an evaluated argument is a scalar or
`None`, and its text is the argument's. -/
theorem partRead_text {store : Array Value} {part : Sum String Operand} (h : PartLoads store part) (call : GetterCall) :
    Ended.Writes (partRead store part).value ∧ (partRead store part).value.show = partText store part := by
  match part, h with
  | .inl t, _ => exact ⟨.inl ⟨t, rfl⟩, by simp [partRead, Written.value, Value.show, partText]⟩
  | .inr _, ⟨_, .val typed⟩ => exact ⟨(typed.written call).2.1, rfl⟩
  | .inr _, ⟨_, .loc slot part typed⟩ =>
    have held : ValueOf _ _ := typed.valueOf
    refine ⟨?_, rfl⟩
    simpa only [partRead, Written.value, operandValue, slot, part, Option.bind_some, Option.getD_some]
      using (held.written call).2.1

/-- The value that `print` keeps of an evaluated argument dies with no
call. -/
theorem partRead_dies {store : Array Value} {part : Sum String Operand} (h : PartLoads store part) (call : GetterCall)
    {v : Value} {made : Option Bool} (read : partRead store part = .inr (v, made)) : destroyWith call v = pure () := by
  match part, h with
  | .inl _, _ => cases read
  | .inr _, ⟨_, .val typed⟩ => cases read; exact (typed.written call).2.2
  | .inr _, ⟨_, .loc slot part typed⟩ =>
    cases read
    simpa only [operandValue, slot, part, Option.bind_some, Option.getD_some] using (typed.valueOf.written call).2.2

/-- Reading an evaluated argument of `print` keeps what `partRead` says. -/
theorem partRead_read {m : Machine} {part : Sum String Operand} (h : PartLoads m.store part) (prog : Program) (n : Nat)
    (env : Env) :
    ReadOnly (shownPart (loadOperand prog n env) part) m
      (partRead m.store part) := by
  match part, h with
  | .inl _, _ => exact ReadOnly.pure _ m
  | .inr _, ⟨_, .loc slot part typed⟩ =>
    simp only [partRead, operandValue, slot, part, Option.bind_some, Option.getD_some]
    refine (readPart slot part typed).bind ?_
    rw [(typed.valueOf.written (loadGetter prog n env)).1]
    exact ReadOnly.pure _ m
  | .inr (.val v), ⟨t, .val typed⟩ =>
    refine (OperandAt.loadExact (.val typed) prog n env).bind ?_
    simp only [operandValue]
    rw [(typed.written (loadGetter prog n env)).1]
    rcases typed with ⟨rfl, -⟩ | typed
    · exact ReadOnly.pure _ m
    · cases typed <;> exact ReadOnly.pure _ m

/-- The arguments of `print` are evaluated, left to right, from the machine `m`, and every one is read, with no
change, from the machine the last one leaves. -/
theorem writtenArgsOrder {prog : Program} {env : Env} {args : List Expr} {n : Nat} {m : Machine}
    {P : List (Sum String Operand) → Machine → Prop}
    (parts : RunsAs (args.mapM (printPart (evalOperand prog n env))) m P)
    (loads : ∀ os s, P os s → ∀ part ∈ os, PartLoads s.store part) :
    RunsAs (Interp.writtenArgs env (evalOperand prog n env) (loadOperand prog n env) args (loadGetter prog n env)) m
      (fun vs s => ∃ os, P os s ∧ vs = os.map (partRead s.store)) := by
  obtain ⟨early, alike⟩ := writtenArgs_turns env (evalOperand prog n env) (loadOperand prog n env) args (loadGetter prog n env)
  refine RunsAs.unraised (RunsAs.bind (RunsAs.unmap (post := P) (f := fun items => items.map (·.2)) ?_) fun items s h => ?_) alike
  · rw [printItem_parts]; exact parts
  have each : ∀ item ∈ items, PartLoads s.store item.2 := fun item mem => loads _ s h _ (List.mem_map_of_mem mem)
  have two : (items.all (partRank ·.2 == 2)) = true := by
    simp only [List.all_eq_true, beq_iff_eq]
    intro item mem
    have load := each item mem
    generalize item.2 = part at load
    match part, load with
    | .inl _, _ => rfl
    | .inr _, ⟨_, typed⟩ => exact typed.rank
  rw [two]
  refine (ReadOnly.mapM _ (partRead s.store ·.2) s items fun item mem => partRead_read (each item mem) prog n env).runs.weaken ?_
  rintro _ _ ⟨rfl, rfl⟩; exact ⟨_, h, by simp⟩

/-- The order in which the arguments of `print` are written: they are
evaluated, left to right, from the machine `m`, and every one is read, with
no change, from the machine the last one leaves, which gives the values with
the texts, of which those that die once they are written do so with no call. -/
theorem writtenOrder {prog : Program} {env : Env} {args : List Expr} {n : Nat} {m : Machine}
    {P : List (Sum String Operand) → Machine → Prop}
    (parts : RunsAs (args.mapM (printPart (evalOperand prog n env))) m P)
    (loads : ∀ os s, P os s → ∀ part ∈ os, PartLoads s.store part) :
    RunsAs (writtenArgs env (evalOperand prog n env) (loadOperand prog n env) args (loadGetter prog n env)) m
      (fun vs s => ∃ os, P os s ∧ (∀ v ∈ vs, Ended.Writes v.value) ∧
        (vs.map fun v => v.value.show) = os.map (partText s.store) ∧
        destroyWritten (loadGetter prog n env) (writtenTemps vs) = pure ()) := by
  refine (writtenArgsOrder parts loads).weaken ?_
  rintro _ s ⟨os, h, rfl⟩
  have each := loads os s h
  have temps : ∀ literal : Bool, ∀ v ∈ (os.map (partRead s.store)).filterMap (fun
      | .inr (v, some l) => if l == literal then some v else none
      | _ => none), destroyWith (loadGetter prog n env) v = pure () := by
    intro literal v mem
    obtain ⟨read, held, kept⟩ := List.mem_filterMap.mp mem
    obtain ⟨part, among, rfl⟩ := List.mem_map.mp held
    split at kept
    · rename_i read
      split at kept
      · cases kept; exact partRead_dies (each part among) _ read
      · cases kept
    · cases kept
  have dies : ∀ vs : List Value, (∀ v ∈ vs, destroyWith (loadGetter prog n env) v = pure ()) →
      destroyWritten (loadGetter prog n env) vs = pure () := by
    intro vs all
    unfold destroyWritten
    have all : ∀ v ∈ vs.reverse, destroyWith (loadGetter prog n env) v = pure () := fun v mem => all v (List.mem_reverse.mp mem)
    generalize vs.reverse = rs at all ⊢
    induction rs with
    | nil => rfl
    | cons v rest ih =>
      rw [List.forM_eq_forM, List.forM_cons, all v (.head _)]
      exact ih fun w mem => all w (.tail _ mem)
  refine ⟨os, h, fun v mem => ?_, ?_, dies _ fun v mem => (List.mem_append.mp mem).elim (temps false v) (temps true v)⟩
  · obtain ⟨part, among, rfl⟩ := List.mem_map.mp mem
    exact (partRead_text (each part among) (loadGetter prog n env)).1
  · rw [List.map_map]
    exact List.map_congr_left fun part among => (partRead_text (each part among) (loadGetter prog n env)).2

/-- Writing the line of the values `vs` changes no cell that was there: the line was in a new
one. The output gets parts that join to the line, unless a part of a character waits there,
which the line then comes after. -/
theorem lineRuns {vs : List Written} (all : ∀ v ∈ vs, Ended.Writes v.value) (call : GetterCall) (m : Machine) :
    RunsAs (writeLine call 1 (Ended.lineValues vs)) m (fun _ s => ∃ (sent : List String) (output : Array String) (system : Option System),
      String.join sent = " ".intercalate (vs.map fun v => v.value.show) ++ "\n" ∧
      s = {m with store := m.store.push Ended.lineLeft, output, system} ∧
      (NothingWaits m.system → output = m.output ++ sent.toArray ∧ system = m.system)) := by
  obtain ⟨sent, text, run⟩ := Ended.lineSent (Ended.lineValues_writes all)
  intro depth writable
  rcases run m.output m.system with ⟨output, system, plain, still, ends⟩ | ⟨_, _, _, ends⟩
  · rw [ends call {m with depth, deferred := []} writable rfl rfl]
    exact ⟨⟨rfl, rfl, writable.1, writable.2.1, still writable.2.2⟩, sent, output, system, text.trans (Ended.lineValues_show vs), rfl, plain⟩
  · obtain ⟨_, stops⟩ := ends call {m with depth, deferred := []} writable rfl rfl
    rw [stops]
    exact ⟨trivial, nofun⟩

/-- The turn of the only thread does not end. -/
theorem turnRuns (m : Machine) : RunsAs turn m (fun _ s => s = m) := by
  intro depth writable
  have alone : (turn {m with depth, deferred := []}) = .done () {m with depth, deferred := []} := by
    change (if m.threads.others > 0 then Pausing.pause else pure () : EvalM Unit) _ = _
    rw [writable.2.1]; rfl
  unfold Pausing.solo
  rw [alone]
  exact ⟨⟨rfl, rfl, writable⟩, rfl⟩

/-- The order of `print`: its arguments are evaluated, left to right,
from the machine `m`, in the order of `print`'s arguments; every one is
read, with no change, from the machine the last one leaves; and the line
of the texts read is written there, in parts that join to it, after every
line the arguments wrote. The line takes one more cell of the store. A part
of a character that the program wrote as bytes may wait on the output
(`NothingWaits`). The line then goes after it, or the run stops outside the
subset, and nothing is said of the output. -/
theorem printOrder {prog : Program} {env : Env} {args : List Expr} {refs : Bool} {n : Nat}
    {m : Machine} {P : List (Sum String Operand) → Machine → Prop} {post : Env → Machine → Prop}
    (bare : ∀ f rest, args ≠ .funRef f :: rest)
    (parts : RunsAs (args.mapM (printPart (evalOperand prog n env))) m P)
    (loads : ∀ os s, P os s → ∀ part ∈ os, PartLoads s.store part)
    (finish : ∀ os s, P os s → ∀ (sent : List String) (output : Array String) (system : Option System),
      String.join sent = " ".intercalate (os.map (partText s.store)) ++ "\n" →
      (NothingWaits s.system → output = s.output ++ sent.toArray ∧ system = s.system) →
      post env {s with store := s.store.push Ended.lineLeft, output, system}) :
    RunsAs (execStmt prog (n + 1) refs env (.print args)) m post := by
  apply RunsAs.nested 1
  show RunsAs (printStmt (evalOperand prog n env) (loadOperand prog n env) env args (loadGetter prog n env)) m post
  unfold printStmt
  rw [Ended.printLine_plain bare]
  simp only [bind_assoc, pure_bind]
  refine (turnRuns m).bind ?_
  rintro _ _ rfl
  refine (writtenOrder parts loads).bind ?_
  rintro vs s ⟨os, held, all, texts, dies⟩
  refine (lineRuns all _ s).bind ?_
  rintro _ _ ⟨sent, output, system, joined, rfl, plain⟩
  rw [dies]
  exact (ReadOnly.pure () _).bindRuns (RunsAs.pure (finish os s held sent output system (by rw [joined, texts]) plain))

end MojoGrimoire.Soundness
