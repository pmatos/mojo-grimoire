import MojoGrimoire.Soundness.ListStore
import MojoGrimoire.Soundness.ScalarCallValue

/-! A list method, which is no operator method, resolves its receiver, a list variable that is no
reference, and evaluates any scalar operand before updating the selected list cell. -/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- `append` and `pop` run as `listMethodOn` runs them: the methods that
take elements out to destroy them are others. -/
theorem listMethodRun_plain (drop : Value → EvalM Unit) (fuel : Nat) (r : Ref) {name : Name}
    (vs : List Value) (plain : name = "append" ∨ name = "pop") :
    listMethodRun drop fuel r name vs = listMethodOn r name vs := by
  unfold listMethodRun
  rcases plain with rfl | rfl <;> split <;>
    simp_all [arrayGetName, show extendSpanLength "append" = none from rfl,
      show extendSpanLength "pop" = none from rfl]

/-- `append` and `pop` evaluate their arguments, and leave no temporary
to destroy. The elements read by `count`, `__contains__` and `resize` and
the span read by `extend` use other argument rules. -/
theorem listArgs_plain (locate : Place → EvalM Ref) (eval : Expr → EvalM Value)
    (result : Expr → EvalM Result) {name : Name}
    (args : List Expr) (plain : name = "append" ∨ name = "pop") :
    listArgs locate eval result name args = (·, []) <$> args.mapM eval := by
  unfold listArgs
  rcases plain with rfl | rfl <;> rfl

/-- A list method of a variable first locates its list and evaluates its
arguments. Those arguments may overwrite scalars, and the method's own
update determines its final store. Discarding the scalar or `None`
result does not alter that store. -/
theorem evalListMethod {prog : Program} {env : Env} {m : Machine} {x name : Name} {b : Binding}
    {es : List Value} {loc : Nat} {t : Ty} {args : List Expr} {Arg : List Value → Prop}
    {post : Array Value → Prop} (lookup : env.lookup x = some b) (root : b.ref = ⟨loc, []⟩)
    (slot : m.store[loc]? = some (.list es)) (notOperator : BinOp.ofMethod name = none)
    (plain : name = "append" ∨ name = "pop") (fuel : Nat) (discard : Bool)
    (arg : ∀ n < fuel, Executes (args.mapM (evalExpr prog n env)) m
      (fun vs store => Arg vs ∧ Overwrites env m.store store))
    (method : ∀ vs s, Arg vs → Overwrites env m.store s.store →
      Executes (listMethodOn ⟨loc, []⟩ name vs) s (fun r store => Returns t r ∧ post store)) :
    Executes (evalCall prog fuel env (.method (.var x) name args) [] [] [] discard) m
      (fun r store => Returns (if discard then .noneType else t) r ∧ post store) := by
  cases fuel with
  | zero => exact Executes.out _ _
  | succ n =>
    rw [evalCall]
    simp only [List.isEmpty_nil, ite_true, List.filter_nil, bind_assoc]
    apply Executes.nested 1
    simp only [seqMethodCall, notOperator, Option.isSome_none, Bool.false_and, Bool.false_eq_true, ite_false]
    apply (readVariableRef lookup prog n m).bindExec
    rw [root]
    apply (readListRoot slot).bindExec
    simp only [listCall, bind_assoc]
    rw [listArgs_plain _ _ _ _ plain, bind_map_left]
    apply (arg n (Nat.lt_succ_self n)).bind
    rintro vs s0 ⟨hv, grown⟩
    apply (dropEmptyRead prog n env s0).bindExec
    rw [listMethodRun_plain _ _ _ _ plain]
    apply (method vs s0 hv grown).bind
    rintro r s1 ⟨returns, stored⟩
    obtain ⟨w, rfl, typed⟩ := returns
    have made : madeBy 0 [] [] = [] := rfl
    simp only [made, dropMade, Result.owned, bind_pure_unit]
    apply (dropEmptyRead prog n env s1).bindExec
    cases discard
    · simp only [Bool.false_eq_true, ite_false, Bool.false_and, pure_bind]
      apply (dropEmptyRead prog n env s1).bindExec
      exact Executes.pure ⟨⟨w, rfl, typed⟩, stored⟩
    · simp only [ite_true, pure_bind, Bool.true_and]
      have safe := destroy_returned (r := .value w) (t := t) ⟨w, rfl, typed⟩ prog n s1
      refine safe.bind fun _ s2 same => ?_
      apply (dropEmptyRead prog n env s2).bindExec
      exact Executes.pure ⟨⟨.none, rfl, .inl ⟨rfl, rfl⟩⟩, same ▸ stored⟩

/-- A checked list receiver is a writable list variable, initialized when the
checker enforces initialization. -/
def ListReceiver (strict : Prop) (vars : List VarState) (x : Name) (u : Ty) : Prop :=
  ∃ v, vars.find? (·.name == x) = some v ∧ ScalarAccess v.access ∧ v.ty = .list u ∧
    (u = .int ∨ u = .bool) ∧ v.access ≠ .readOnly ∧ (strict → initialized v.uninit [] = true)

/-- A list method of an initialized local keeps the frame when its
replacement has the same element type. Its argument can write scalars,
and the method changes only the list's own root. -/
theorem evalListMethodFrame {prog : Program} {env : Env} {m : Machine} {vars : List VarState}
    {x name : Name} {strict : Prop} {u t : Ty} {args : List Expr} {Arg : List Value → Prop}
    (frame : ScalarFrame prog m.store vars env)
    (receiver : ListReceiver strict vars x u) (live : strict)
    (notOperator : BinOp.ofMethod name = none) (plain : name = "append" ∨ name = "pop")
    (fuel : Nat) (discard : Bool)
    (arg : (u = .int ∨ u = .bool) → ∀ n < fuel, Executes (args.mapM (evalExpr prog n env)) m
      (fun vs store => Arg vs ∧ Overwrites env m.store store))
    (method : ∀ loc es vs s, s.store[loc]? = some (.list es) → (∀ w ∈ es, ScalarValue u w) → Arg vs →
      Executes (listMethodOn ⟨loc, []⟩ name vs) s (fun r store => Returns t r ∧
        ∃ ws, store = s.store.set! loc (.list ws) ∧ ∀ w ∈ ws, ScalarValue u w)) :
    Executes (evalCall prog fuel env (.method (.var x) name args) [] [] [] discard) m
      (fun r store => Returns (if discard then .noneType else t) r ∧
        ScalarFrame prog store vars env ∧ Confined env env m.store store) := by
  obtain ⟨v, found, access, list, elem, writable, init⟩ := receiver
  have nameEq : v.name = x := eq_of_beq (List.find?_some (p := fun v : VarState => v.name == x) found)
  obtain ⟨loc, w, lookup, slot, cell⟩ :=
    frame.lookupLocal (List.mem_of_find?_eq_some found) access (fun S eq => by rw [list] at eq; cases eq)
  have complete := cell.full (init live)
  rw [list] at complete
  cases complete with
  | scalar typed => cases typed
  | @list _ es _ typed =>
    have named : ∃ b ∈ env, b.2.ref.loc = loc := ⟨(v.name, varBinding loc v), lookup_mem lookup, rfl⟩
    have nameLookup : env.lookup x = some (varBinding loc v) := nameEq ▸ lookup
    refine evalListMethod nameLookup rfl slot notOperator plain fuel discard (arg elem) ?_
    intro vs s given grown
    apply (method loc es vs s (grown.list slot) typed given).weaken
    rintro r _ ⟨returned, ws, updated, scalars⟩
    have kept := (frame.overwrite grown).writeSame (nameEq.symm ▸ found) lookup writable
      (cell.replaceList list elem scalars)
    exact ⟨returned, updated.symm ▸ kept,
      (Confined.ofOverwrites grown).trans (updated.symm ▸ Confined.set (.list ws) named fun _ _ eq => by rw [grown.list slot] at eq; cases eq)⟩

/-- Evaluating the one argument of a list method gives a scalar of its
expected type and preserves the receiver. -/
theorem listMethodArg {prog : Program} {vars : List VarState} {env : Env} {m : Machine} {a : Expr} {u : Ty}
    {fuel : Nat} (frame : ScalarFrame prog m.store vars env) (calls : SafeCalls prog fuel)
    (typed : ScalarTyped prog vars a u) (scalar : u = .int ∨ u = .bool) :
    Executes ([a].mapM (evalExpr prog fuel env)) m (fun vs store =>
      (∃ w, vs = [w] ∧ ScalarValue u w) ∧ Overwrites env m.store store) := by
  have value : ValueTy u := by rcases scalar with h | h <;> simp [ValueTy, h]
  simp only [List.mapM_cons, List.mapM_nil, pure_bind]
  apply (frame.eval calls typed value).value.bind
  rintro w s ⟨typed, grown⟩
  exact Executes.pure ⟨⟨w, rfl, typed.scalar scalar⟩, grown⟩

/-- `append` adds the typed scalar to its list and preserves the frame. -/
theorem evalAppendFrame {prog : Program} {env : Env} {m : Machine} {vars : List VarState}
    {x : Name} {strict : Prop} {u : Ty} {e : Expr} {fuel : Nat}
    (frame : ScalarFrame prog m.store vars env) (calls : SafeCalls prog fuel)
    (receiver : ListReceiver strict vars x u) (live : strict) (typed : ScalarTyped prog vars e u) (discard : Bool) :
    Executes (evalCall prog fuel env (.method (.var x) "append" [e]) [] [] [] discard) m
      (fun r store => Returns .noneType r ∧ ScalarFrame prog store vars env ∧ Confined env env m.store store) := by
  have run := evalListMethodFrame (name := "append") (t := .noneType) frame receiver live rfl
    (.inl rfl) fuel discard
    (fun elem n lt => listMethodArg frame (calls.mono (Nat.le_of_lt lt)) typed elem)
  refine (run ?_).weaken (by simp only [ite_self]; exact fun _ _ facts => facts)
  intro loc es vs s slot contents given
  obtain ⟨w, rfl, valued⟩ := given
  refine (appendRoot slot w).weaken ?_
  rintro _ _ ⟨rfl, updated⟩
  refine ⟨⟨_, rfl, .inl ⟨rfl, rfl⟩⟩, _, updated, fun a mem => ?_⟩
  rcases List.mem_append.mp mem with old | new
  · exact contents a old
  · rw [List.mem_singleton.mp new]
    exact valued.narrow

/-- `pop()` removes and returns the last scalar; the list keeps its type. -/
theorem evalPopLastFrame {prog : Program} {env : Env} {m : Machine} {vars : List VarState}
    {x : Name} {strict : Prop} {u : Ty} {fuel : Nat}
    (frame : ScalarFrame prog m.store vars env)
    (receiver : ListReceiver strict vars x u) (live : strict) (discard : Bool) :
    Executes (evalCall prog fuel env (.method (.var x) "pop" []) [] [] [] discard) m
      (fun r store => Returns (if discard then .noneType else u) r ∧
        ScalarFrame prog store vars env ∧ Confined env env m.store store) := by
  refine evalListMethodFrame (Arg := (· = [])) frame receiver live rfl (.inr rfl) fuel
    discard
    (fun _ _ _ => Executes.pure ⟨rfl, Overwrites.refl _ _⟩) ?_
  intro loc es vs s slot contents given
  subst vs
  exact (popLastRoot slot contents).weaken fun _ _ ⟨returned, updated⟩ =>
    ⟨returned, _, updated, fun w mem => contents w ((List.dropLast_sublist _).subset mem)⟩

/-- `pop(i)` locates and removes an element whose index is in bounds. Its
index expression may overwrite scalar locals, while the list keeps its
element type after removing the element. -/
theorem evalPopIndexFrame {prog : Program} {env : Env} {m : Machine} {vars : List VarState}
    {x : Name} {strict : Prop} {u : Ty} {i : Expr} {fuel : Nat}
    (frame : ScalarFrame prog m.store vars env) (calls : SafeCalls prog fuel)
    (receiver : ListReceiver strict vars x u) (live : strict) (typed : ScalarTyped prog vars i .int) (discard : Bool) :
    Executes (evalCall prog fuel env (.method (.var x) "pop" [i]) [] [] [] discard) m
      (fun r store => Returns (if discard then .noneType else u) r ∧
        ScalarFrame prog store vars env ∧ Confined env env m.store store) := by
  refine evalListMethodFrame frame receiver live rfl (.inr rfl) fuel discard
    (fun _ n lt => listMethodArg frame (calls.mono (Nat.le_of_lt lt)) typed (.inl rfl)) ?_
  intro loc es vs s slot contents given
  obtain ⟨w, rfl, valued⟩ := given
  exact (popIndexRoot slot contents w valued).weaken fun _ _ ⟨returned, j, _, updated⟩ =>
    ⟨returned, es.eraseIdx j, updated, fun w mem => contents w (List.mem_of_mem_eraseIdx mem)⟩

end MojoGrimoire.Soundness
