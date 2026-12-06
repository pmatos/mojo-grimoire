import MojoGrimoire.Soundness.ScalarOrder

/-!
Consequences of the order theorems of `MojoGrimoire.Soundness.ScalarOrder`,
derived by proof. In `x + e`, the variable `x` is read from the machine
that `e` leaves, so a write to `x` in `e` shows in the sum. In `x and e`,
`x` is read before `e` runs, and `e` runs only when `x` is true. A
variable passed by value is located when it is evaluated, and the call
reads its cell once every argument is evaluated. The outputs that pin the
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
    exact ⟨⟨.int, .loc slot (.int k), .inl rfl⟩, ⟨.int, .val (ScalarValue.int j).valueOf, .inl rfl⟩⟩
  · rintro _ _ ob s ⟨rfl, -⟩ hq
    obtain ⟨⟨k, slot⟩, j, rfl⟩ := ints ob s hq
    simp only [operandValue, slot, Option.getD_some]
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
    exact ⟨.bool, .loc slot (.bool c), .inr rfl⟩
  · rintro _ _ ⟨rfl, rfl⟩ truth
    simp only [operandValue, slot, Option.getD_some, truthOf, Option.some.injEq] at truth
    subst truth
    simp [operandValue, slot]
  · rintro _ _ ⟨rfl, rfl⟩ truth
    simp only [operandValue, slot, Option.getD_some, truthOf, Option.some.injEq] at truth
    exact right.weaken fun _ _ h => .inr ⟨by simpa using truth, h⟩

/-- A variable passed to a `read` parameter is located, not read, when
the call's arguments are evaluated. -/
example {prog : Program} {env : Env} {x : Name} {l : Nat} {owned : Bool} {ty : Ty} {isRef : Bool}
    {n : Nat} {m : Machine} {copyResult : Expr → EvalM Result}
    (lookup : env.lookup x = some ⟨⟨l, []⟩, owned, ty, isRef⟩) :
    ReadOnly (prepareArg prog (placeRef prog n env) (evalOperand prog n env) (evalResult prog n env ·)
      copyResult ⟨.read, "a", .int⟩ (.place (.var x))) m (.load (.loc ⟨l, []⟩)) :=
  prepareVar lookup rfl

/-- The call reads such an argument from the machine that the last
argument leaves: it passes the value its cell holds there. -/
example {s : Machine} {l : Nat} {w : Value} (slot : s.store[l]? = some w) :
    pendingValue s.store (.load (.loc ⟨l, []⟩)) = .value w := by
  simp [pendingValue, operandValue, slot]

end MojoGrimoireTest.Soundness.OperandOrder
