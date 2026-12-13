import MojoGrimoireProofs.Check.ElaborationTypePreCall

/-!
Binary and short-circuit operations in the type pass.
-/

namespace MojoGrimoire.Check.TypeCleanup

open MojoGrimoire.Core MojoGrimoire.Elab SlotPreservation ElaborationFrame RootCleanup CallInput

theorem empty_end (p : Program) (t : Ty) (target : Option Place) : endDrops p [] t target = pure t := rfl

theorem arith_drops (p : Program) (asRef : Bool) (op : BinOp) (a b : Expr) (pre early post : List Place)
    (late : Bool) (target : Option Place) (scalar : Bool) (arith : (op == .and || op == .or) = false) :
    checkExprAs p asRef (.withDrops (.binary op a b) pre early post) late target scalar =
      (do let t ← checkExprAs p asRef (.binary op a b) late target scalar; endDrops p (pre ++ (early ++ post)) t) := by
  rw [checkExprAs.eq_def,checkExprAs.eq_def]
  simp only [checkBinaryTemps,arith,Bool.false_eq_true,ite_false,List.append_nil,empty_end,bind_assoc,pure_bind]
  cases a <;> rfl

/-- An arithmetic operation or comparison with releases before and after it
gives the type of its accepted unwrapped check, and keeps every visible
declaration, in a quiet state outside instantiation. -/
theorem arith_wrapped (p : Program) (s mid : State) (asRef : Bool) (op : BinOp) (a b : Expr) (pre early post : List Place)
    (late : Bool) (target : Option Place) (scalar : Bool) (t : Ty) (arith : (op == .and || op == .or) = false)
    (value : (checkExprAs p asRef (.binary op a b) late target scalar).run s = .ok (t,mid))
    (quiet : Silent mid) (phase : mid.phase ≠ .inst) (eligible : ∀ q ∈ pre ++ (early ++ post), Legal p mid q) :
    ∃ out, Same mid out ∧
      (checkExprAs p asRef (.withDrops (.binary op a b) pre early post) late target scalar).run s = .ok (t,out) := by
  obtain ⟨out,frame,closed⟩ := end_target p mid (pre ++ (early ++ post)) t none quiet phase (.inl eligible)
  exact ⟨out,frame,by rw [arith_drops p asRef op a b pre early post late target scalar arith,bind_value value]; exact closed⟩

theorem zip_aligned (f : VarState → VarState → VarState) (a b : List VarState) (h : Aligned a b)
    (keeps : ∀ v w, bindingKey v = bindingKey w → bindingKey (f v w) = bindingKey v) :
    Aligned a (List.zipWith f a b) := by
  induction a generalizing b with
  | nil => rfl
  | cons v vs ih =>
    cases b with
    | nil => cases h
    | cons w ws =>
      simp only [Aligned,List.map_cons,List.cons.injEq] at h
      simp only [Aligned,List.zipWith_cons_cons,List.map_cons,List.cons.injEq]
      exact ⟨(keeps v w h.1).symm,ih ws h.2⟩

theorem join_aligned (a b : State) (h : Aligned a.vars b.vars) : Aligned a.vars (joinStates a b).vars := by
  unfold joinStates
  by_cases la : a.live = true
  · by_cases lb : b.live = true
    · simp only [la,lb,Bool.not_true,Bool.false_eq_true,ite_false]
      exact zip_aligned _ a.vars b.vars h (fun v w _ => rfl)
    · simp only [la,lb,Bool.not_true,Bool.false_eq_true,ite_false]
      simp only [Bool.not_eq_true] at lb
      simp only [Bool.not_false,ite_true]; exact Aligned.refl _
  · simp at la; simp [la]; exact h

/-- A short-circuit operation's lifetime check in a quiet state outside
instantiation. Its legal releases on both paths keep every visible
declaration, and its right operand is checked after the releases of the
left operand's cells. When that check keeps the shape of the bindings, the
joined state keeps the shape of the state the right operand leaves. -/
theorem logic_quiet (p : Program) (op : BinOp) (lhs rhs : Expr) (pre post : List Place) (right : CheckM Ty)
    (s : State) (quiet : Silent s) (phase : s.phase ≠ .inst)
    (skipped : ∀ q ∈ post.filter (!(tempsIn rhs).contains ·) ++ pre, Legal p s q) :
    ∃ start, Same s start ∧ ∀ t after, right.run start = .ok (t,after) → Aligned start.vars after.vars →
      ∃ final, Same after final ∧ (checkLogicTemps p op lhs rhs pre post right).run s = .ok (t,final) := by
  let ends := (pre ++ post ++ exprDrops rhs).map (fun q => (splitPlace q).1)
  by_cases plain : (ends.isEmpty && !s.vars.any (isTempName ·.name)) = true
  · refine ⟨s,Same.refl s,fun t after ran _ => ⟨after,Same.refl after,?_⟩⟩
    have getS : (get : CheckM State).run s = .ok (s,s) := rfl
    unfold checkLogicTemps
    rw [bind_value getS]
    simp only [ends] at plain
    simp only [plain,ite_true]
    exact ran
  · obtain ⟨short,shortSame,shortRan⟩ := end_target p s _ .noneType none quiet phase (.inl skipped)
    obtain ⟨start,startSame,startRan⟩ := end_target p s pre .noneType none quiet phase
      (.inl fun q h => skipped q (List.mem_append_right _ h))
    refine ⟨start,startSame,fun t after ran shape => ?_⟩
    let possible := match lhs with
      | .bool b => if b == (op == BinOp.or) then short else after
      | _ => joinStates after short
    have joined : Aligned after.vars possible.vars := by
      have toShort : Aligned after.vars short.vars := shape.symm.trans (startSame.1.symm.trans shortSame.1)
      cases lhs <;> try exact join_aligned after short toShort
      rename_i b
      by_cases pick : (b == (op == BinOp.or)) = true
      · simp only [possible,pick,ite_true]; exact toShort
      · simp only [possible,pick,Bool.false_eq_true,ite_false]; exact Aligned.refl _
    let vars := List.zipWith (fun v j => if isTempName v.name || ends.contains v.name then j else v)
      after.vars possible.vars
    refine ⟨{after with vars},⟨zip_aligned _ _ _ joined ?_,rfl⟩,?_⟩
    · intro v j same
      split <;> first | exact same.symm | rfl
    · have getS : (get : CheckM State).run s = .ok (s,s) := rfl
      unfold checkLogicTemps
      rw [bind_value getS]
      simp only [ends] at plain
      simp only [plain,Bool.false_eq_true,ite_false]
      have getOf : ∀ st : State, (get : CheckM State).run st = .ok (st,st) := fun _ => rfl
      have setOf : ∀ st st' : State, (set st' : CheckM PUnit).run st = .ok ((),st') := fun _ _ => rfl
      rw [bind_value shortRan,bind_value (getOf short),bind_value (setOf short s),bind_value startRan,
        bind_value ran,bind_value (getOf after)]
      cases lhs <;> rfl

/-- The check of a binary operation's operands, given whether its operands
are checked late and the check that ends its hidden cells. -/
def operandCheck (p : Program) (op : BinOp) (a b : Expr) (delayed : Bool) (right : CheckM Ty → CheckM Ty) :
    CheckM Ty :=
  checkBinary p op a b (typeArg p a) (typeArg p b) (checkExprAs p · a delayed)
    (checkExprAs p · b delayed) (match a with | .list _ es => ownArgs p es | _ => pure ())
    (fun fit prm => do let _ ← checkArg p fit (binaryMethod op) prm .operand b) right

/-- A short-circuit operation with releases and the same operation without
them run the same check of their operands, and differ only in the lifetime
check of their hidden cells. -/
theorem logic_drops (p : Program) (asRef : Bool) (op : BinOp) (a b : Expr) (pre early post : List Place)
    (late : Bool) (target : Option Place) (scalar : Bool) (logic : (op == .and || op == .or) = true) :
    checkExprAs p asRef (.withDrops (.binary op a b) pre early post) late target scalar =
        operandCheck p op a b false (checkLogicTemps p op a b pre (early ++ post)) ∧
      checkExprAs p asRef (.binary op a b) late target scalar =
        operandCheck p op a b false (checkLogicTemps p op a b [] []) := by
  constructor <;> rw [checkExprAs.eq_def] <;> simp only [checkBinaryTemps,logic,ite_true] <;> cases a <;> rfl

end MojoGrimoire.Check.TypeCleanup
