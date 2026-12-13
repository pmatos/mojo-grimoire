import MojoGrimoire.Soundness.ScalarOrder
import MojoGrimoire.Soundness.ScalarPrepare

/-!
Consequences of the order theorems of `MojoGrimoire.Soundness.ScalarOrder`,
derived by proof. In `x + e`, the variable `x` is read from the machine
that `e` leaves, so a write to `x` in `e` shows in the sum. In `x and e`,
`x` is read before `e` runs, and `e` runs only when `x` is true. In
`f(x, e)`, the call passes the value `x` holds once `e` has run. In
`a + b`, the lines `a` prints come before those `b` prints. `print(x, e)`
writes the value `x` holds once `e` has run, after the lines `e` prints.
The outputs that pin the
same orders against the reference compiler are in
`MojoGrimoireTest.Soundness.Arguments`, `MojoGrimoireTest.Soundness.CallOperands`
and `MojoGrimoireTest.Soundness.MutArguments`.
-/

namespace MojoGrimoireTest.Soundness.OperandOrder

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp MojoGrimoire.Soundness

/-- `x + e` adds the `Int` that `x` holds once `e` has run, on whatever
machine `e` leaves, its output included. -/
example {prog : Program} {env : Env} {x : Name} {l : Nat} {owned : Bool} {ty : Ty} {isRef : Bool}
    {e : Expr} {n : Nat} {m : Machine} {Q : Operand → Machine → Prop}
    (lookup : env.lookup x = some ⟨⟨l, []⟩, owned, ty, isRef⟩)
    (right : RunsAs (evalOperand prog n env e) m Q)
    (ints : ∀ ob s, Q ob s → (∃ k, s.store[l]? = some (.int k)) ∧ ∃ j, ob = .val (.int j)) :
    RunsAs (evalExpr prog (n + 1) env (.binary .add (.place (.var x)) e)) m (fun v s =>
      ∃ ob k j, Q ob s ∧ s.store[l]? = some (.int k) ∧ ob = .val (.int j) ∧ v = .int (wrap (k + j))) := by
  apply binaryOrder (Pa := fun oa s => oa = .loc ⟨l, []⟩ ∧ s = m) (Pb := fun _ ob s => Q ob s)
    ⟨by simp, by simp⟩ (operandVar lookup prog n m).runs (fun _ _ ⟨_, same⟩ => same ▸ right)
  · rintro _ _ ob s ⟨rfl, -⟩ hq
    obtain ⟨⟨k, slot⟩, j, rfl⟩ := ints ob s hq
    exact ⟨⟨.int, .loc slot rfl (.int k), .inl rfl⟩, ⟨.int, .val (ScalarValue.int j).valueOf, .inl rfl⟩⟩
  · rintro _ _ ob s ⟨rfl, -⟩ hq
    obtain ⟨⟨k, slot⟩, j, rfl⟩ := ints ob s hq
    simp only [operandValue, slot, Option.bind_some, Value.get, Option.getD_some]
    exact RunsAs.pure ⟨_, k, j, hq, slot, rfl, rfl⟩

/-- `x and e` reads the `Bool` that `x` holds before `e` runs: when it
is `False`, the result is `False` and nothing runs; when it is `True`,
`e` runs from the same machine and gives the result. -/
example {prog : Program} {env : Env} {x : Name} {l : Nat} {owned : Bool} {ty : Ty} {isRef : Bool}
    {e : Expr} {n : Nat} {m : Machine} {c : Bool} {Q : Value → Machine → Prop}
    (lookup : env.lookup x = some ⟨⟨l, []⟩, owned, ty, isRef⟩) (slot : m.store[l]? = some (.bool c))
    (right : RunsAs (evalExpr prog n env e) m Q) :
    RunsAs (evalLogic prog (n + 1) env false (.place (.var x)) e [] []) m (fun v s =>
      (c = false ∧ v = .bool false ∧ s = m) ∨ (c = true ∧ Q v s)) := by
  apply logicOrder (Pa := fun oa s => oa = .loc ⟨l, []⟩ ∧ s = m) (by simp [copiedTest, boolTest])
    (operandVar lookup prog n m).runs
  · rintro _ _ ⟨rfl, rfl⟩
    exact ⟨.bool, .loc slot rfl (.bool c), .inr rfl⟩
  · rintro _ _ ⟨rfl, rfl⟩ truth
    simp only [operandValue, slot, Option.bind_some, Value.get, Option.getD_some, truthOf,
      Option.some.injEq] at truth
    subst truth
    simp [operandValue, slot, Value.get]
  · rintro _ _ ⟨rfl, rfl⟩ truth
    simp only [operandValue, slot, Option.bind_some, Value.get, Option.getD_some, truthOf,
      Option.some.injEq] at truth
    exact right.weaken fun _ _ h => .inr ⟨by simpa using truth, h⟩

/-- In `f(x, e)`, with `x` passed to a `read` parameter, the call passes
the `Int` that `x` holds once `e` has been evaluated: `x` is located,
not read, then `e` runs, and the call reads `x` from the machine `e`
leaves. -/
example {prog : Program} {env : Env} {f x : Name} {fd : FunDecl} {q : Param} {e : Expr}
    {l : Nat} {owned : Bool} {ty : Ty} {isRef : Bool} {n : Nat} {m : Machine}
    {Q : Pending → Machine → Prop} {R : Result → Machine → Prop}
    (struct : findStruct prog f = none) (found : findCallee prog f = some fd)
    (params : fd.params = [⟨.read, "a", .int⟩, q]) (noOut : q.conv ≠ .out) (noOrigin : fd.origin = none)
    (lookup : env.lookup x = some ⟨⟨l, []⟩, owned, ty, isRef⟩)
    (second : RunsAs (do
      let p ← prepareArg prog (placeRef prog (n + 1) env) (evalOperand prog (n + 1) env)
        (evalResult prog (n + 1) env ·) (evalResult prog n env ·) q e
      intElemArg prog env q e p) m Q)
    (loads : ∀ p s, Q p s → PendingLoads s.store p ∧ ∃ k, s.store[l]? = some (.int k))
    (call : ∀ p s k, Q p s → s.store[l]? = some (.int k) →
      RunsAs (callFun prog (n + 3) fd [.value (.int k), pendingValue s.store p]
        (callEnd prog (n + 3) env false [.load (.loc ⟨l, []⟩), p])) s R) :
    RunsAs (evalCall prog (n + 4) env (.call f [.place (.var x), e]) [] [] [] false) m R := by
  have first := prepareVar (prog := prog) (n := n + 2) (m := m)
    (copyResult := fun a => evalResult prog (n + 1) env a) lookup (prm := ⟨.read, "a", .int⟩) rfl
  have ordinary : ∀ p ∈ fd.params, p.conv ≠ .out := by
    intro p mem
    rw [params] at mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · simp
    · exact noOut
  apply callOrder (Pargs := fun ps s => ∃ p, ps = [.load (.loc ⟨l, []⟩), p] ∧ Q p s) struct found ordinary noOrigin
  · rw [params]
    refine argsOrder (P := fun p s => p = .load (.loc ⟨l, []⟩) ∧ s = m)
      (first.runs.bind fun p s hp => ?_) fun p0 s0 h => ?_
    · rw [intElemArg_var]; exact RunsAs.pure hp
    · obtain ⟨eq, same⟩ := h
      subst eq same
      exact argsOrder second fun p s h => argsDone ⟨p, rfl, h⟩
  · rintro _ s ⟨p, rfl, h⟩ r mem
    obtain ⟨lp, k, slot⟩ := loads p s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact ⟨.int, .loc slot rfl (.int k), .inl rfl⟩
    · exact lp
  · rintro _ s ⟨p, rfl, h⟩
    obtain ⟨_, k, slot⟩ := loads p s h
    simp only [List.map_cons, List.map_nil, pendingValue, operandValue, slot, Option.bind_some,
      Value.get, Option.getD_some]
    exact call p s k h slot
  · intro r s h
    simpa using h

/-- In `a + b`, the lines that `a` prints come before those that `b`
prints. -/
example {prog : Program} {env : Env} {a b : Expr} {n : Nat} {m : Machine} {la lb : Array String}
    (left : RunsAs (evalOperand prog n env a) m fun oa s =>
      s.output = m.output ++ la ∧ ∃ i, oa = .val (.int i))
    (right : ∀ s, s.output = m.output ++ la → RunsAs (evalOperand prog n env b) s fun ob s' =>
      s'.output = s.output ++ lb ∧ ∃ j, ob = .val (.int j)) :
    RunsAs (evalExpr prog (n + 1) env (.binary .add a b)) m fun _ s =>
      s.output = m.output ++ la ++ lb := by
  apply binaryOrder (Pb := fun oa ob s => s.output = m.output ++ la ++ lb ∧
      (∃ i, oa = .val (.int i)) ∧ ∃ j, ob = .val (.int j)) ⟨by simp, by simp⟩ left
  · rintro oa s ⟨out, ha⟩
    exact (right s out).weaken fun _ _ ⟨out', hb⟩ => ⟨by rw [out', out], ha, hb⟩
  · rintro _ _ _ _ _ ⟨_, ⟨i, rfl⟩, ⟨j, rfl⟩⟩
    exact ⟨⟨.int, .val (ScalarValue.int i).valueOf, .inl rfl⟩, ⟨.int, .val (ScalarValue.int j).valueOf, .inl rfl⟩⟩
  · rintro _ _ _ s _ ⟨out, ⟨i, rfl⟩, ⟨j, rfl⟩⟩
    exact RunsAs.pure out

/-- `print(x, e)` writes the `Int` that `x` holds once `e` has run, on a
line after those that `e` prints. -/
example {prog : Program} {env : Env} {x : Name} {l : Nat} {owned : Bool} {ty : Ty} {isRef : Bool}
    {e : Expr} {refs : Bool} {n : Nat} {m : Machine} {lb : Array String}
    (lookup : env.lookup x = some ⟨⟨l, []⟩, owned, ty, isRef⟩) (notStr : ∀ t, e ≠ .str t)
    (right : RunsAs (evalOperand prog n env e) m fun ob s =>
      s.output = m.output ++ lb ∧ (∃ k, s.store[l]? = some (.int k)) ∧ ∃ j, ob = .val (.int j)) :
    RunsAs (execStmt prog (n + 1) refs env (.print [.place (.var x), e])) m fun env' s =>
      env' = env ∧ ∃ k j, s.store[l]? = some (.int k) ∧
        s.output = (m.output ++ lb).push (" ".intercalate [(Value.int k).show, (Value.int j).show]) := by
  apply printOrder (P := fun os s => s.output = m.output ++ lb ∧
    ∃ k j, s.store[l]? = some (.int k) ∧ os = [.inr (.loc ⟨l, []⟩), .inr (.val (.int j))])
  · refine partsOrder (P := fun part s => part = .inr (.loc ⟨l, []⟩) ∧ s = m) ?_ ?_
    · rw [printPart_operand _ (by simp)]
      exact ((operandVar lookup prog n m).bind (ReadOnly.pure (Sum.inr (α := String) (Operand.loc ⟨l, []⟩)) m)).runs
    rintro _ s ⟨rfl, hs⟩
    rw [hs]
    refine partsOrder (P := fun part s => s.output = m.output ++ lb ∧ (∃ k, s.store[l]? = some (.int k)) ∧
      ∃ j, part = .inr (.val (.int j))) ?_ fun _ _ ⟨out, ⟨k, slot⟩, j, eq⟩ => partsDone ⟨out, k, j, slot, eq ▸ rfl⟩
    rw [printPart_operand _ notStr]
    exact right.bind fun _ _ ⟨out, slot, j, eq⟩ => RunsAs.pure ⟨out, slot, j, eq ▸ rfl⟩
  · rintro _ s ⟨_, k, j, slot, rfl⟩ part mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact ⟨.int, .loc slot rfl (.int k)⟩
    · exact ⟨.int, .val (ScalarValue.int j).valueOf⟩
  · rintro _ s ⟨out, k, j, slot, rfl⟩
    refine ⟨rfl, k, j, slot, ?_⟩
    simp [partText, operandValue, slot, out, Value.get, Value.narrow]

end MojoGrimoireTest.Soundness.OperandOrder
