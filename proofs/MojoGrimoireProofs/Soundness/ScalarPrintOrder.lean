import MojoGrimoireProofs.Soundness.OutputWrites
import MojoGrimoireProofs.Soundness.ScalarOrder

/-!
The order in which `print` evaluates and reads its arguments, stated over
the machines that they leave, as `MojoGrimoireProofs.Soundness.ScalarOrder`
states that of the other operations.
`print` evaluates its arguments left to right, each from the machine the
one before it leaves, reads them all from the machine the last one
leaves, and writes its line there, after every line its arguments wrote.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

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

/-- Arguments whose first is no name of a function have no layout. -/
theorem splitLayout_plain {args : List Expr} (plain : ∀ f rest, args ≠ .funRef f :: rest) :
    splitLayout args = (none, args) := by
  unfold splitLayout
  split
  · exact absurd rfl (plain _ _)
  · rfl

/-- Without a layout, a line goes to the output of the program, all at once. -/
theorem printLine_plain {args : List Expr} (plain : ∀ f rest, args ≠ .funRef f :: rest) (operand : Expr → EvalM Operand)
    (load : Operand → EvalM Value) (call : GetterCall) : printLine operand load args call = (do
      turn
      let (written, temps) ← writtenParts operand load args call .buffer
      writeText 1 (written " " "\n")
      return temps) := by
  have output : splitOutput args = (args, none) := by
    unfold splitOutput
    split
    · exact absurd rfl (plain _ _)
    · rfl
  have direct : writesDirectly args = false := by
    unfold writesDirectly
    split
    · exact absurd rfl (plain _ _)
    · rfl
  unfold printLine
  simp only [output, outputNumber, pure_bind, direct, Bool.false_eq_true, ite_false]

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

/-- With no `sep` and no `end` among the arguments, the texts of all of them
are written with the given ones. -/
theorem plainLayout_text (sep stop : String) (parts : List String) :
    ({} : TextLayout).text sep stop parts = sep.intercalate parts ++ stop := by
  have all : ∀ k, (parts.zipIdx k).foldr (init := []) (fun (p, i) after =>
      if (none : Option Nat) == some i || (none : Option Nat) == some i then after
      else match after with
        | q :: rest => if ([] : List Nat).contains (i + 1) then (p ++ q) :: rest else p :: q :: rest
        | [] => [p]) = parts := by
    induction parts with
    | nil => intro _; rfl
    | cons p ps ih =>
      intro k
      rw [List.zipIdx_cons, List.foldr_cons, ih (k + 1)]
      cases ps <;> rfl
  unfold TextLayout.text
  simp only [Option.bind_none, Option.getD_none]
  exact congrArg (fun values => sep.intercalate values ++ stop) (all 0)

/-- A scalar, or `None`, writes its text and dies with no call. -/
theorem ValueOf.written {t : Ty} {v : Value} (h : ValueOf t v) (call : GetterCall) :
    shownList v = pure v ∧ writtenText call .buffer v.narrow = pure v.narrow.show ∧ destroyWith call v.narrow = pure () := by
  rcases h with ⟨rfl, -⟩ | h
  · simp [shownList, Value.narrow, writtenText, destroyWith]
  · cases h <;> simp [shownList, Value.narrow, writtenText, destroyWith]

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
    writtenText call .buffer (partRead store part).value = pure (partText store part) := by
  match part, h with
  | .inl _, _ => simp [partRead, Written.value, writtenText, Value.show, partText]
  | .inr _, ⟨_, .val typed⟩ => exact (typed.written call).2.1
  | .inr _, ⟨_, .loc slot part typed⟩ =>
    have held : ValueOf _ _ := typed.valueOf
    simpa only [partRead, Written.value, partText, operandValue, slot, part, Option.bind_some, Option.getD_some]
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
    ReadOnly (match part with
      | .inl t => pure (Sum.inl t)
      | .inr (.loc r) => do pure (.inr ((← shownList (← readRef r)).narrow, none))
      | .inr o => do
        let made ← loadOperand prog n env o
        let v := (← shownList made).narrow
        pure (.inr (v, if made matches .view .. then none else some (o matches .literal ..)))) m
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

/-- The order in which the arguments of `print` are written: they are
evaluated, left to right, from the machine `m`, and every one is read, with
no change, from the machine the last one leaves, which gives the texts, and
the values that die once they are written, with no call. -/
theorem writtenOrder {prog : Program} {env : Env} {args : List Expr} {n : Nat} {m : Machine}
    {P : List (Sum String Operand) → Machine → Prop} (bare : ∀ f rest, args ≠ .funRef f :: rest)
    (parts : RunsAs (args.mapM (printPart (evalOperand prog n env))) m P)
    (loads : ∀ os s, P os s → ∀ part ∈ os, PartLoads s.store part) :
    RunsAs (writtenParts (evalOperand prog n env) (loadOperand prog n env) args (loadGetter prog n env) .buffer) m
      (fun w s => ∃ os, P os s ∧ w.1 = (fun sep stop => sep.intercalate (os.map (partText s.store)) ++ stop) ∧
        destroyWritten (loadGetter prog n env) w.2 = pure ()) := by
  have sink : (Sink.buffer != Sink.text) = true := rfl
  unfold writtenParts Interp.writtenArgs
  rw [splitLayout_plain bare]
  simp only [sink, ite_true, pure_bind, bind_assoc]
  refine RunsAs.bind (q := P) parts fun os s h => ?_
  have each := loads os s h
  refine (loadFirst_staged _ _ (partRead s.store) os s _ (fun part mem => partRead_read (each part mem) prog n env)
    (fun part mem => ?_) (fun part mem => ?_)).bindRuns ?_
  · match part, each part mem with
    | .inl _, _ => simp
    | .inr _, ⟨_, typed⟩ => simp [typed.rank]
  · match part, each part mem with
    | .inl _, _ => rfl
    | .inr _, ⟨_, typed⟩ => cases typed <;> rfl
  have texts : ∀ os : List (Sum String Operand), (∀ part ∈ os, PartLoads s.store part) →
      (os.map (partRead s.store)).mapM (fun v => writtenText (loadGetter prog n env) .buffer v.value) = pure (os.map (partText s.store)) := by
    intro os each
    induction os with
    | nil => rfl
    | cons part os ih =>
      rw [List.map_cons, List.mapM_cons, partRead_text (each part (.head _)), ih fun p mem => each p (.tail _ mem)]
      simp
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
  have readTexts := texts os each ▸ ReadOnly.pure (os.map (partText s.store)) s
  simp only [Option.getD_none]
  refine readTexts.bindRuns (RunsAs.pure ⟨os, h, ?_, ?_⟩)
  · funext sep stop
    exact plainLayout_text sep stop _
  · exact dies _ fun v mem => (List.mem_append.mp mem).elim (temps false v) (temps true v)

/-- Writing a line changes no cell of the store. The output gets the line, unless a
part of a character waits there, which the line then comes after. -/
theorem writeTextRuns (line : String) (m : Machine) :
    RunsAs (writeText 1 line) m (fun _ s => ∃ output system, s = {m with output, system} ∧
      (NothingWaits m.system → output = m.output.push line ∧ system = m.system)) := by
  intro depth writable
  rcases writeText_ends line m.output m.system with ⟨output, system, plain, still, ends⟩ | ⟨_, _, ends⟩
  · rw [ends {m with depth, deferred := []} rfl rfl]
    exact ⟨⟨rfl, rfl, writable.1, writable.2.1, still writable.2.2⟩, output, system, rfl, plain⟩
  · rw [ends {m with depth, deferred := []} rfl rfl]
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
of the texts read is written there, after every line the arguments
wrote. A part of a character that the program wrote as bytes may wait on the
output (`NothingWaits`). The line then goes after it, or the run stops outside the
subset, and nothing is said of the output. -/
theorem printOrder {prog : Program} {env : Env} {args : List Expr} {refs : Bool} {n : Nat}
    {m : Machine} {P : List (Sum String Operand) → Machine → Prop} {post : Env → Machine → Prop}
    (bare : ∀ f rest, args ≠ .funRef f :: rest)
    (parts : RunsAs (args.mapM (printPart (evalOperand prog n env))) m P)
    (loads : ∀ os s, P os s → ∀ part ∈ os, PartLoads s.store part)
    (finish : ∀ os s output system, P os s →
      (NothingWaits s.system → output = s.output.push (" ".intercalate (os.map (partText s.store)) ++ "\n") ∧
        system = s.system) →
      post env {s with output, system}) :
    RunsAs (execStmt prog (n + 1) refs env (.print args)) m post := by
  apply RunsAs.nested 1
  show RunsAs (printStmt (evalOperand prog n env) (loadOperand prog n env) env args (loadGetter prog n env)) m post
  unfold printStmt
  rw [printLine_plain bare]
  simp only [bind_assoc, pure_bind]
  refine (turnRuns m).bind ?_
  rintro _ _ rfl
  refine (writtenOrder bare parts loads).bind ?_
  rintro ⟨written, temps⟩ s ⟨os, held, rfl, dies⟩
  refine (writeTextRuns _ s).bind ?_
  rintro _ _ ⟨output, system, rfl, plain⟩
  dsimp only at dies ⊢
  rw [dies]
  exact (ReadOnly.pure () _).bindRuns (RunsAs.pure (finish os s output system held plain))

end MojoGrimoire.Soundness
