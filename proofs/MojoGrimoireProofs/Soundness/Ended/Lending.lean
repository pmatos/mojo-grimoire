import MojoGrimoireProofs.Soundness.Ended.Passing
import MojoGrimoireProofs.Soundness.Ended.StripStructs

/-!
A struct as an argument in both runs: the place of one, which the call borrows,
or a new one, for which both runs make a cell.
-/

namespace MojoGrimoire.Soundness.Ended

open MojoGrimoire.Core MojoGrimoire.Interp MojoGrimoire.Check MojoGrimoire.Elab

variable {t T : Thunk (List Name)} {s S s' S' : St} {v : Value} {h h' h'' : Held} {env : Env} {q : Program} [NoCopies q]
  {α β γ δ : Type} {Q : Post α β} {R : RetPost}

/-- What a new struct with the parts `p` is in both runs: the same value. -/
abbrev NewQ (p : Parts) (h h' : Held) (env : Env) (s S : St) : Post Result Result := fun r r' s' S' =>
  ∃ v, r = .value v ∧ r' = .value v ∧ isStruct v = true ∧ Fits p v ∧ Moves h h' env s.store S.store s'.store S'.store

@[inherit_doc ExprOk]
def MadeOk (q : Program) (n : Nat) : Prop := ∀ {env : Env} {h h' : Held} {c : Name} {p : Parts} {e : Expr} {s S : St}
  {t T : Thunk (List Name)} (st st' : Bool), made q h c e = some h' → structParts q c = some p → Good s S → Scope s.store S.store h env →
  Sim t T (evalResult q n env e false st) (fun N => evalResult (stripProgram q) N env (stripExpr e) false st') s S (NewQ p h h' env s S)

/-- The calls that make a struct, with ends around them or none. -/
inductive Making : Expr → Name → List Expr → Prop
  | call {f : Name} {args : List Expr} : Making (.call f args) f args
  | ends {f : Name} {args : List Expr} {pre early post : List Place} : Making (.withDrops (.call f args) pre early post) f args

omit [NoCopies q] in
theorem made_shape {c : Name} {e : Expr} (acc : made q h c e = some h') : ∃ args, Making e c args ∧ Named c ∧
    stripExpr e = .call c (stripExprs args) := by
  have named {args : List Expr} {pre post : List Place} (acc : construct q h c args pre post = some h') : Named c := by
    rw [construct] at acc
    split at acc
    · cases acc
    · rename_i no
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at no
      exact ⟨no.1.1.2.1, no.1.1.2.2⟩
  rw [made.eq_def] at acc
  split at acc
  · split at acc
    · rename_i e; have e := beq_iff_eq.mp e; subst e
      exact ⟨_, .call, named acc, by rw [stripExpr]⟩
    · cases acc
  · split at acc
    · rename_i e; have e := beq_iff_eq.mp e; subst e
      exact ⟨_, .ends, named acc, by rw [ends_strip, stripExpr]⟩
    · cases acc
  · cases acc

omit [NoCopies q] in
/-- A new struct is an argument that no move gives and that `T(copy=x)` does not make. -/
theorem made_still {c : Name} {e : Expr} (acc : made q h c e = some h') : Unmoved e ∧ Unmoved (stripExpr e) := by
  obtain ⟨_, is, named, strip⟩ := made_shape acc
  rw [strip]
  cases is with
  | call => exact ⟨⟨rfl, .call named.2 _⟩, rfl, .call named.2 _⟩
  | ends => exact ⟨⟨rfl, .ends named.2 _ _ _ _⟩, rfl, .call named.2 _⟩

variable {prog : Program} {callee : Name} {rest : List Expr} {locate : Place → EvalM Ref} {eval : Expr → EvalM Value}
  {opd : Expr → EvalM Operand} {result copyResult : Expr → EvalM Result} {load : Pending → EvalM Arg}
  {prm : Param} {a : Expr}

theorem prepare_lent (conv : prm.conv = .read) (reg : passedByValue prog prm = false) (p : Place) :
    (prepareArg prog env locate opd result copyResult prm (.place p) >>= intElemArg prog env prm (.place p)) =
      (do Pure.pure (.arg (.place (← locate p)))) := by
  have ref : (Conv.read == .ref) = false := rfl
  simp only [prepareArg, Param.viewsLiteral, conv, Expr.asTransfer, reg, Bool.false_eq_true, ite_false, bind_assoc, pure_bind, intElemArg, ref, Bool.and_false]

/-- The cell made for a new struct as an argument. -/
def newArg : Result → EvalM Pending
  | .ref r => Pure.pure (.arg (.place r))
  | .value v => do Pure.pure (.arg (.temp (← alloc v)))

theorem prepare_made (conv : prm.conv = .read) (reg : passedByValue prog prm = false) {c : Name} {args : List Expr} (is : Making a c args)
    (named : Named c) (same : a.asTransfer = a) :
    (prepareArg prog env locate opd result copyResult prm a >>= intElemArg prog env prm a) = (do newArg (← result a)) := by
  have late := lateGetter_of_none prog named.1
  cases is <;>
  · simp only [prepareArg, Param.viewsLiteral, conv, same, lateTemp, lateOperand, Expr.dyingAfter?, Expr.movedApart?, Interp.lateCall, lateElem,
      late, reg, Bool.false_eq_true, ite_false, Option.isSome_none, Bool.or_self, bind_assoc]
    congr 1; funext r
    cases r <;> simp [newArg, intElemArg]

omit [NoCopies q] in
theorem lent_param {c : Name} {p : Parts} (ty : prm.ty = .struct c) (conv : prm.conv = .read) (k : structParts q c = some p) :
    passedByValue q prm = false ∧ passedByValue (stripProgram q) prm = false ∧ Ended.param q prm = some { full := false, parts := some p } := by
  obtain ⟨sd, plain, -⟩ := structParts_plain k
  have by1 {prog : Program} {sd : StructDecl} (plain : plainStruct prog c = some sd) : passedByValue prog prm = false := by
    simp [passedByValue, conv, byValueIn, ty, Ty.byValue, dataStruct, plain_found plain, plain_reg plain]
  exact ⟨by1 plain, by1 (strip_plainStruct plain), by simp [Ended.param, scalarParam, ty, conv, k]⟩

omit [NoCopies q] in
/-- The parameters that the check knows. -/
theorem param_cases {c : Slot} (k : Ended.param q prm = some c) : scalarParam prm = true ∧ c = { full := true } ∨
    ∃ s p, prm.ty = .struct s ∧ prm.conv = .read ∧ structParts q s = some p ∧ c = { full := false, parts := some p } := by
  unfold Ended.param at k
  split at k
  · rename_i scalar; cases k; exact .inl ⟨scalar, rfl⟩
  · split at k
    · rename_i s ty
      split at k
      · rename_i conv
        obtain ⟨p, parts, rfl⟩ := Option.map_eq_some_iff.mp k
        exact .inr ⟨s, p, ty, by simpa using conv, parts, rfl⟩
      · cases k
    · cases k

omit [NoCopies q] in
theorem params_cons {ps : List Param} {g : Held} (k : Ended.params q (prm :: ps) = some g) :
    ∃ c g', prm.name ≠ "$frame" ∧ Ended.param q prm = some c ∧ Ended.params q ps = some g' ∧ g = (prm.name, c) :: g' := by
  rw [Ended.params] at k
  split at k
  · cases k
  · rename_i no
    obtain ⟨c, kc, k⟩ := Option.bind_eq_some_iff.mp k
    obtain ⟨g', k', rfl⟩ := Option.map_eq_some_iff.mp k
    exact ⟨c, g', by simpa using no, kc, k', rfl⟩

omit [NoCopies q] in
/-- A struct as an argument: the place of one or a new one. -/
theorem lendStep {n : Nat} (M : MadeOk q n) {c : Name} {p : Parts} (ty : prm.ty = .struct c) (conv : prm.conv = .read)
    (plain : Named callee) (parts : structParts q c = some p)
    (acc : lend q h c a = some h')
    (g : Good s S) (sc : Scope s.store S.store h env)
    {rest rest' : List Expr} {made made' : List (Pending × Expr)}
    {eval : Expr → EvalM Value} {eval' : Nat → Expr → EvalM Value} {load : Pending → EvalM Arg} {load' : Nat → Pending → EvalM Arg}
    {opd : Expr → EvalM Operand} {opd' : Nat → Expr → EvalM Operand}
    {result copy : Expr → EvalM Result} {result' copy' : Nat → Expr → EvalM Result} (er : ∀ a, result a = evalResult q n env a)
    (er' : ∀ N a, result' N a = evalResult (stripProgram q) N env a) :
    Sim t T (prepareCallArg q env callee rest (placeRef q n env) eval opd result copy load made prm a)
      (fun N => prepareCallArg (stripProgram q) env callee rest' (placeRef (stripProgram q) N env) (eval' N) (opd' N) (result' N) (copy' N)
        (load' N) made' prm (stripExpr a)) s S
      fun P P' s' S' => ∃ a r k, P = .arg a ∧ P' = .arg a ∧ Lent s'.store S'.store p r ∧ Borrows env s.store.size r a k ∧ k ≤ s'.store.size ∧
        Moves h h' env s.store S.store s'.store S'.store := by
  obtain rfl := funext er; obtain rfl := funext fun N => funext (er' N)
  have noRef : prm.conv ≠ .ref := by rw [conv]; decide
  obtain ⟨reg, reg', -⟩ := lent_param ty conv parts
  have still : Unmoved a ∧ Unmoved (stripExpr a) := by
    rw [lend.eq_def] at acc
    split at acc
    · rw [stripExpr]; exact ⟨⟨rfl, .place _⟩, rfl, .place _⟩
    · exact made_still acc
  simp only [prepare_frame plain noRef still.1, prepare_frame plain noRef still.2]
  refine Sim.framed _ _ ?_
  rw [lend.eq_def] at acc
  split at acc
  · rename_i p'
    split at acc
    · rename_i is
      cases acc
      have is : h.at p' = some p := by rw [← parts]; exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp is).2
      obtain ⟨b, r, look, l, own, det, named, way⟩ := lentRef (q := q) (prog := stripProgram q) (t' := t) (T := T) sc is
      rw [stripExpr]
      simp only [prepare_lent conv reg, prepare_lent conv reg']
      refine Sim.apart (P := fun P s' => P = .arg (.place r) ∧ s' = s) ((own n).and fun a st ⟨e, e'⟩ => ?_) (det.bind .pure) fun P st ⟨e, e'⟩ => ?_
      · subst e; exact .pure ⟨rfl, e'⟩
      · rw [e']; exact ⟨g, .place r, r, _, e, rfl, l, .place look named (by rw [way]; rfl), Nat.le_refl _, .refl sc⟩
    · cases acc
  · obtain ⟨args, is, named, strip⟩ := made_shape acc
    have sim := M (t := t) (T := T) false false acc parts g sc
    rw [prepare_made conv reg is named (made_same acc), strip]
    simp only [prepare_made conv reg' .call named rfl]
    rw [strip] at sim
    refine sim.bind fun r r' s' S' g ⟨v, e, e', is, fits, m⟩ => ?_
    subst e e'
    have no {P : Prop} : isStruct v = false → P := fun e => by rw [is] at e; cases e
    have new {a : Array Value} : (a.push v)[a.size]? = some v := by simp
    refine Sim.apart (P := fun P s'' => P = .arg (.temp ⟨s'.store.size, []⟩) ∧ s'' = { s' with store := s'.store.push v })
      (Sure.own ((detAlloc v).bind .pure)) (Sure.det ((detAlloc v).bind .pure)) fun P st ⟨e, e'⟩ => ?_
    have e' : st = s'.store.push v := congrArg St.store e'
    subst e'
    refine ⟨g.push no no, .temp ⟨s'.store.size, []⟩, ⟨s'.store.size, []⟩, _, e, by rw [g.size],
      ⟨v, v, new, ?_, is, rfl, fits⟩, .temp rfl m.size, by simp, m.trans (push_moves g m.scope v v)⟩
    have := new (a := S'.store)
    rwa [← g.size] at this

end MojoGrimoire.Soundness.Ended
