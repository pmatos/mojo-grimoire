import MojoGrimoire.Interp.Run
import MojoGrimoireProofs.Soundness.ListLen
import MojoGrimoireProofs.Soundness.ScalarPrintValue
import MojoGrimoireProofs.Soundness.ScalarScope
import MojoGrimoireProofs.Soundness.StructCallCheck

/-!
An expression statement that is no place evaluates its expression and
discards the result. Calls, `len` and `print` included, still run in the
mode that discards their result, and other scalar expressions evaluate
normally before their value is destroyed. A place is only located, and an
element evaluates its index to be located. When every function is safe to call with less fuel,
any writes replace scalars of the caller's variables with scalars of the
same types. The frame holds after the statement.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

variable {prog : Program}

/-- An expression statement that is neither a place nor `p^` keeps the
scope and the postcondition of its value evaluation, because destroying
that result changes no cell. -/
theorem execExprStmt {prog : Program} {e refs env m fuel} {P : Array Value → Prop}
    (place : ∀ p, e ≠ .place p) (transfer : ∀ p, e ≠ .transfer p)
    (evaluated : ∀ k < fuel, Executes (evalResult prog k env e true) m
      (fun r store => (∃ t, Returns t r) ∧ P store)) :
    Executes (execStmt prog fuel refs env (.expr e)) m (fun env' store => env' = env ∧ P store) := by
  cases fuel with
  | zero => exact Executes.out _ _
  | succ n =>
    rw [execStmt_expr_other prog (n + 1) refs env place transfer]
    apply Executes.nested 1
    apply (evaluated n (Nat.lt_succ_self n)).bind
    rintro r s ⟨returned, grown⟩
    obtain ⟨t, v, rfl, typed⟩ := returned
    simp only [Result.owned]
    apply (destroy_returned (r := .value v) ⟨v, rfl, typed⟩ prog n s).bind
    intro _ _ same
    exact Executes.pure ⟨rfl, same ▸ grown⟩

/-- The step that a field name names is found without a change. -/
theorem fieldStepRead (prog : Program) (env : Env) (q : Place) (f : Name) (m : Machine) :
    ∃ step, ReadOnly (fieldStep prog env q f) m step := by
  unfold fieldStep
  split
  · split
    · exact ⟨.listLength (trivialType m.trivial.get _), ReadOnly.ofStep fun _ => rfl⟩
    · exact ⟨_, ReadOnly.pure _ m⟩
  · exact ⟨_, ReadOnly.pure _ m⟩

/-- Locating a place that starts from a variable reads nothing and writes
nothing, whatever fields follow it. -/
theorem placeRefRootRead (prog : Program) (fuel : Nat) (p : Place) (x : Name) (env : Env)
    (m : Machine) (b : Binding) (root : placeRoot p = some x) (name : env.lookup x = some b) :
    ∃ r, ReadOnly (placeResult prog fuel env p) m (.ref r) := by
  match p, root with
  | .var y, root =>
    have same : y = x := by simpa [placeRoot] using root
    cases same
    exact ⟨b.ref, variableResult name prog fuel m⟩
  | .field q f, root =>
    cases fuel with
    | zero => exact ⟨b.ref, ReadOnly.out _ m⟩
    | succ n =>
      obtain ⟨r, read⟩ := placeRefRootRead prog n q x env m b root name
      obtain ⟨step, named⟩ := fieldStepRead prog env q f m
      refine ⟨{ r with path := r.path ++ [step] }, ?_⟩
      rw [placeResult, placePart]
      exact ReadOnly.nested 1 (read.bind (named.bind (ReadOnly.pure _ m)))
  | .index q i, root => simp [placeRoot] at root
  | .transferred q, root => simp [placeRoot] at root
  | .deref _ _, root => simp [placeRoot] at root
termination_by structural p

/-- Locating a place of the fragment that is no element reads nothing: a
variable, or a field of a `read` struct parameter, is only located in its
cell. -/
theorem placeRef_read {prog : Program} {strict : Prop} {vars : List VarState} {env : Env} {m : Machine}
    {p : Place} {t : Ty} (fuel : Nat) (typed : ScalarTypedAs prog strict vars (.place p) t)
    (notElem : ∀ q i, p ≠ .index q i) (frame : ScalarFrame prog m.store vars env) :
    ∃ r, ReadOnly (placeResult prog fuel env p) m (.ref r) := by
  obtain ⟨x, v, found, root⟩ : ∃ x v, vars.find? (·.name == x) = some v ∧ placeRoot p = some x := by
    cases typed with
    | var found | refVar found => exact ⟨_, _, found, rfl⟩
    | field found root => exact ⟨_, _, found, root⟩
    | elem => exact absurd rfl (notElem _ _)
  have mem := List.mem_of_find?_eq_some found
  have name : v.name = x := eq_of_beq (List.find?_some (p := fun v : VarState => v.name == x) found)
  obtain ⟨b, lookup⟩ : ∃ b, env.lookup v.name = some b := by
    by_cases plain : ScalarAccess v.access
    · obtain ⟨_, _, ⟨_, lookup⟩, -⟩ := frame.cells v mem plain
      exact ⟨_, lookup⟩
    · obtain ⟨b, lookup, -⟩ := frame.refBindings v mem plain
      exact ⟨b, lookup⟩
  exact placeRefRootRead prog fuel p x env m b root (name ▸ lookup)

/-- Nothing is a result of the type of `None`. -/
theorem returnsNone {r : Result} (none : r = .value .none) : ∃ t, Returns t r :=
  ⟨.noneType, .none, none, .inl ⟨rfl, rfl⟩⟩

/-- A call on a line of its own discards the result and keeps the
effect of the call, including any writes to borrowed fields. -/
theorem execDiscardedCall {prog : Program} {f : Name} {args : List Expr} {env m fuel}
    {P : Array Value → Prop}
    (discarded : ∀ k < fuel, Executes (evalCall prog k env (.call f args) [] [] [] true) m
      (fun r store => (∃ t, Returns t r) ∧ P store)) :
    Executes (execStmt prog fuel false env (.expr (.call f args))) m
      (fun inner store => inner = env ∧ P store) := by
  have result : ∀ k < fuel, Executes (evalResult prog k env (.call f args) true) m
      (fun r store => (∃ t, Returns t r) ∧ P store) := by
    intro k lt
    cases k with
    | zero => exact Executes.out _ _
    | succ k =>
      rw [evalResult]
      exact (discarded k (by omega)).nested 1
  exact execExprStmt (refs := false) (place := fun p h => by cases h)
    (transfer := fun p h => by cases h) result

/-- A call statement keeps the caller's variables, and the types of their cells. -/
theorem RunsStmt.call {prog : Program} {res : Ty} {vars : List VarState} {f : Name} {args : List Expr}
    {t : Ty} (typed : ScalarTyped prog vars (.call f args) t) (free : structFree prog f = true) :
    RunsStmt prog res vars vars true (.expr (.call f args)) := by
  apply RunsStmt.ofExec
  intro fuel env m calls frame
  have discarded : ∀ k < fuel, Executes (evalCall prog k env (.call f args) [] [] [] true) m
      (fun r store => (∃ t, Returns t r) ∧ Overwrites env m.store store) := by
    intro k lt
    cases typed with
    | call callee _ _ arity typedArgs places exclusive changeable =>
      have argsRun : ArgsRun prog vars env _ args :=
        ⟨arity, typedArgs, fun a prm hp direct => evalTyped (typedArgs a prm hp direct), places, exclusive, changeable⟩
      exact (evalCall_returns true callee argsRun (calls.mono (Nat.le_of_lt lt)) frame).weaken
        fun _ _ ⟨discarded, _, grown⟩ => ⟨discarded rfl, grown⟩
    | len free builtin _ arg =>
      exact (evalCall_len true k free builtin lenOf_int fun j less => evalListArg_int j
        (evalScalarTyped arg (.inl rfl)) (calls.mono (by omega)) frame).weaken fun _ _ ⟨discarded, _, grown⟩ => ⟨returnsNone (discarded rfl), grown⟩
    | lenList free builtin _ found access list init =>
      obtain ⟨_, es, cap, -, -, read⟩ := lenArg_list (prog := prog) frame found access list (init trivial)
      exact (evalCall_len (P := (· = .list es cap)) true k free builtin (lenOf_list es cap)
        fun j _ => Gives.exec ⟨_, rfl, read j⟩).weaken fun _ _ ⟨discarded, _, grown⟩ => ⟨returnsNone (discarded rfl), grown⟩
    | construct _ cons | initializer _ cons => simp [constructs_free free] at cons
    | print printFree builtin _ arity typedArgs scalar =>
      refine (evalCall_print true k printFree builtin (firstArg_typed arity typedArgs)
        (tempsList_fills fun a mem => have ⟨t, among⟩ := zip_partner arity.symm mem; (typedArgs a t among).fills) arity
        (fun a t hm => evalScalarTyped (typedArgs a t hm) (by
          rcases scalar t (List.of_mem_zip hm).2 with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)))
        scalar (calls.mono (Nat.le_of_lt lt)) frame).weaken fun _ _ h => ⟨returnsNone h.1, h.2⟩
  apply (execDiscardedCall discarded).weaken
  rintro _ store ⟨same, grown⟩
  rw [same]
  exact ScopePost.same (frame.overwrite grown) rfl (Confined.ofOverwrites grown)

/-- A place on a line of its own that is no element keeps the scope and the
values of its variables: it is only located. -/
theorem RunsStmt.exprPlace {prog : Program} {strict : Prop} {res : Ty} {vars : List VarState} {p : Place}
    {t : Ty} (typed : ScalarTypedAs prog strict vars (.place p) t) (notElem : ∀ q i, p ≠ .index q i) :
    RunsStmt prog res vars vars true (.expr (.place p)) := by
  apply RunsStmt.ofExec
  intro fuel env m calls frame
  cases fuel with
  | zero => exact Executes.out m _
  | succ n =>
    rw [execStmt_expr_place_succ prog n false env p]
    obtain ⟨r, read⟩ := placeRef_read n typed notElem frame
    refine Executes.nested 1 ?_
    refine read.executes.bind ?_
    rintro _ s ⟨-, same⟩
    refine Executes.pure ?_
    rw [same]
    exact ScopePost.same frame rfl (Confined.refl env m.store)

/-- An element of a list variable on a line of its own keeps the scope and
the types of the values of its variables: it is located, which evaluates
its index and may stop at an index out of bounds. -/
theorem RunsStmt.exprElem {prog : Program} {res : Ty} {vars : List VarState} {x : Name} {i : Expr} {t : Ty}
    (typed : ScalarTyped prog vars (.place (.index (.var x) i)) t) :
    RunsStmt prog res vars vars true (.expr (.place (.index (.var x) i))) := by
  apply RunsStmt.ofExec
  intro fuel env m calls frame
  cases fuel with
  | zero => exact Executes.out m _
  | succ n =>
    rw [execStmt_expr_place_succ prog n false env]
    cases typed with
    | field _ root => simp [placeRoot] at root
    | @elem _ v u _ found access list _ init index =>
      obtain ⟨loc, es, cap, ⟨_, lookup⟩, slot, typed⟩ := frame.lookupList found access list (init trivial)
      refine Executes.nested 1 ((elemResult lookup (show (varBinding loc v _).ref = ⟨loc, []⟩ from rfl) slot typed.2 n
        fun k lt => (frame.eval (calls.mono (by omega)) index (.inl rfl)).value).bind ?_)
      rintro _ s ⟨_, -, -, grown⟩
      exact Executes.pure (ScopePost.same (frame.overwrite grown) rfl (Confined.ofOverwrites grown))

/-- A statement evaluating an expression of the fragment that is no place
keeps its scope and the types of the values of its variables. -/
theorem RunsStmt.expr {prog : Program} {res : Ty} {vars : List VarState} {P : List (Name × Ty)} {e : Expr} {t : Ty}
    (typed : ScalarTyped prog vars e t) (expr : opExpr prog P e = true)
    (place : ∀ q, e ≠ .place q) :
    RunsStmt prog res vars vars true (.expr e) := by
  by_cases transfer : ∃ q, e = .transfer q
  · obtain ⟨q, rfl⟩ := transfer
    simp [opExpr] at expr
  by_cases call : ∃ f args, e = .call f args
  · obtain ⟨f, args, rfl⟩ := call
    exact .call typed (opExpr_free expr)
  apply RunsStmt.ofExec
  intro fuel env m calls frame
  have evalEq (k : Nat) : evalResult prog k env e true = evalResult prog k env e := by
    cases k with
    | zero => rfl
    | succ k =>
      cases e with
      | call f args => exact (call ⟨f, args, rfl⟩).elim
      | _ => first | rfl | simp [opExpr] at expr
  have result : ∀ k < fuel, Executes (evalResult prog k env e true) m
      (fun r store => Returns t r ∧ Overwrites env m.store store) := by
    intro k lt
    rw [evalEq k]
    exact (frame.eval (calls.mono (Nat.le_of_lt lt)) typed (typed.valueTy (opExpr_notConstruct expr))).result
  apply (execExprStmt (refs := false) place
    (transfer := fun p h => transfer ⟨p, h⟩) fun k lt => (result k lt).weaken fun _ _ h => ⟨⟨_, h.1⟩, h.2⟩).weaken
  rintro _ _ ⟨rfl, grown⟩
  exact ScopePost.same (frame.overwrite grown) rfl (Confined.ofOverwrites grown)

end MojoGrimoire.Soundness
