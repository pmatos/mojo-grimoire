import MojoGrimoire.Check.ElaborationWraps

/-!
The wrapping lemmas the elaboration proof uses: a wrapping of itself for a
free expression, an operand in its second wrapper, an assigned index that is
a bare place released once it is read, and the hidden cells of an index. The
last part, `elabExpr_wraps`, shows that elaboration of a free expression
gives a wrapping of it.
-/

namespace MojoGrimoire.Check.TypeCleanup

open MojoGrimoire.Core MojoGrimoire.Elab

/-- A place read, with the slots whose last use it is released once it is
read: the elaborated place wraps it in a single wrapper. -/
theorem placeDrops_wraps {p q : Place} (pre : List Place) (w : WrapsPlace p q) :
    WrapsInner (.place p) (withDropsOf (.place q) pre [] []) := by
  unfold withDropsOf
  split
  · exact .plain (.place w)
  · exact .placeDrops pre w

/-- The releases of a place read are a single wrapper, which is never the
second wrapper that releases the hidden cells of an index. -/
theorem IndexHeld.placeDrops {p q : Place} (pre : List Place) :
    IndexHeld (.place p) (.withDrops (.place q) pre [] []) := by
  intro e due h
  have h1 : (.place q : Expr) = .withDrops e [] [] [] := by
    have := congrArg (fun z => match z with | .withDrops w _ _ _ => w | _ => .int 0) h
    simp at this
  exact absurd h1 (by intro h'; cases h')

/-- A place read releases `indexEarly`, the slots whose last use it is, in
a single wrapper before the subscript. -/
theorem indexEarly_wraps (ctx : Ctx) (e out : Expr) (keep : List Place) (b : Bool) (w : Wraps e out) :
    WrapsInner e (withDropsOf out (indexEarly ctx e out keep b) [] []) := by
  by_cases empty : (indexEarly ctx e out keep b).isEmpty = true
  · rw [withDropsOf_empty (List.isEmpty_iff.mp empty)]
    exact .plain w
  · have ne : (indexEarly ctx e out keep b).isEmpty = false := by
      rw [List.isEmpty_eq_false_iff]
      simpa using empty
    rw [withDropsOf_nonempty ne]
    have guard : (b && isPlace e) = true := by
      by_cases hg : (b && isPlace e) = true
      · exact hg
      · exfalso
        have z : indexEarly ctx e out keep b = [] := by
          unfold indexEarly
          rw [ite_eq_right hg]
        rw [z] at ne
        simp at ne
    have hplace : isPlace e = true := ((Bool.and_eq_true _ _).mp guard).2
    obtain ⟨p, rfl⟩ := isPlace_iff.mp hplace
    cases w with
    | place wp => exact .placeDrops _ wp

/-- A place read releases its last uses in one wrapper before the
subscript; the releases due after the index wrap that only when it has
none, since a place read makes no hidden cell. -/
theorem indexExpr_wraps (ctx : Ctx) (e : Expr) (keep : List Place) (b : Bool) (i : Expr) (due : List Place)
    (defer : Bool) (w : Wraps e i) : WrapsInner e (indexExpr ctx e keep b i due defer) := by
  cases defer with
  | true =>
    simp only [indexExpr, ite_true]
    exact indexEarly_wraps ctx e i keep b w
  | false =>
    simp only [indexExpr, Bool.false_eq_true, ite_false]
    by_cases early : (indexEarly ctx e i keep b).isEmpty = true
    · rw [withDropsOf_empty (List.isEmpty_iff.mp early)]
      split
      · exact .after due w
      · exact .plain w
    · split
      · rename_i htrue
        exact absurd (((Bool.and_eq_true _ _).mp htrue).1) early
      · exact indexEarly_wraps ctx e i keep b w

/-- The `indexEarly` releases are never the second wrapper that holds a
hidden cell, and the outer wrapper only exists when `due` is not empty. -/
theorem indexExpr_held (ctx : Ctx) (e : Expr) (keep : List Place) (b : Bool) (i : Expr) (due : List Place)
    (defer : Bool) (w : Wraps e i) (hsub : ∀ p ∈ due, p ∈ tempsIn e) :
    IndexHeld e (indexExpr ctx e keep b i due defer) := by
  cases defer with
  | true =>
    simp only [indexExpr, ite_true]
    by_cases early : (indexEarly ctx e i keep b).isEmpty = true
    · rw [withDropsOf_empty (List.isEmpty_iff.mp early)]
      exact w.held e
    · rw [withDropsOf_nonempty (by rw [List.isEmpty_eq_false_iff]; simpa using early)]
      intro x dx h
      have hempty : indexEarly ctx e i keep b = [] := by
        have := congrArg (fun z => match z with | .withDrops _ e _ _ => e | _ => []) h
        simp at this
        exact this
      rw [hempty] at early
      simp at early
  | false =>
    simp only [indexExpr, Bool.false_eq_true, ite_false]
    by_cases early : (indexEarly ctx e i keep b).isEmpty = true
    · rw [withDropsOf_empty (List.isEmpty_iff.mp early)]
      split
      · rename_i hdue
        have dueNe : due ≠ [] := by
          simp only [Bool.and_eq_true] at hdue
          simpa using hdue.2
        intro x dx h
        simp only [Expr.withDrops.injEq] at h
        obtain ⟨-, -, -, rfl⟩ := h
        intro ht
        exact dueNe (by
          apply List.eq_nil_iff_forall_not_mem.mpr
          intro a ha
          have := hsub a ha
          rw [ht] at this
          simp at this)
      · exact w.held e
    · rw [withDropsOf_nonempty (by rw [List.isEmpty_eq_false_iff]; simpa using early)]
      split
      · rename_i htrue
        exact absurd (((Bool.and_eq_true _ _).mp htrue).1) early
      · intro x dx h
        have hempty : indexEarly ctx e i keep b = [] := by
          have := congrArg (fun z => match z with | .withDrops _ e _ _ => e | _ => []) h
          simp at this
          exact this
        rw [hempty] at early
        simp at early

mutual

/-- An expression with no releases is a wrapping of itself. -/
theorem wraps_refl (e : Expr) (free : exprDropFree e = true) : Wraps e e := by
  match e with
  | .int k => exact .int k
  | .bool b => exact .bool b
  | .str t => exact .str t
  | .place p => exact .place (wrapsPlace_refl p (by simpa [exprDropFree] using free))
  | .transfer p => exact .transfer (wrapsPlace_refl p (by simpa [exprDropFree] using free))
  | .copy p =>
    exact Wraps.copy (pre := []) (early := []) (post := [])
      (wrapsPlace_refl p (by simpa [exprDropFree] using free))
  | .call f args =>
    exact Wraps.call (pre := []) (early := []) (post := [])
      (wrapsList_refl args (by simpa [exprDropFree] using free))
  | .method p m args =>
    simp only [exprDropFree,Bool.and_eq_true] at free
    exact Wraps.method (pre := []) (early := []) (post := []) (wrapsPlace_refl p free.1) (wrapsList_refl args free.2)
  | .unary op a =>
    exact Wraps.unary (pre := []) (early := []) (post := [])
      (wraps_refl a (by simpa [exprDropFree] using free)) (.inr rfl)
  | .binary op a b =>
    simp only [exprDropFree,Bool.and_eq_true] at free
    cases logic : (op == .and || op == .or)
    · exact Wraps.arith (pre := []) (early := []) (post := []) logic (wraps_refl a free.1) (wraps_refl b free.2) (.inr rfl)
    · exact Wraps.logic (pre := []) (post := []) logic (wraps_refl a free.1) (.plain (wraps_refl b free.2))
  | .list t es =>
    have inner := wrapsList_refl es (by simpa [exprDropFree] using free)
    cases int : (t == .int)
    · exact Wraps.list (pre := []) (early := []) (post := []) int inner
    · rw [show t = .int by simpa using int]; exact .intList inner
  | .listInit u es =>
    exact Wraps.listInit (pre := []) (early := []) (post := [])
      (wrapsList_refl es (by simpa [exprDropFree] using free))
  | .temp x v => exact .temp (wraps_refl v (by simpa [exprDropFree] using free))
  | .funRef f => exact .funRef f
  | .callValue t c args =>
    simp only [exprDropFree,Bool.and_eq_true] at free
    exact Wraps.callValue (pre := []) (early := []) (post := []) (wraps_refl c free.1)
      (wrapsList_refl args free.2)
  | .withDrops .. => simp [exprDropFree] at free
termination_by structural e

/-- Operands with no releases are a wrapping of themselves. -/
theorem wrapsList_refl (es : List Expr) (free : listDropFree es = true) : WrapsList es es := by
  match es with
  | [] => exact .nil
  | e :: rest =>
    simp only [listDropFree,Bool.and_eq_true] at free
    exact .cons (wraps_refl e free.1) (wrapsList_refl rest free.2)
termination_by structural es

/-- A place with no releases is a wrapping of itself. -/
theorem wrapsPlace_refl (p : Place) (free : placeDropFree p = true) : WrapsPlace p p := by
  match p with
  | .var x => exact .var x
  | .field q f => exact .field f (wrapsPlace_refl q (by simpa [placeDropFree] using free))
  | .transferred q => exact .transferred (wrapsPlace_refl q (by simpa [placeDropFree] using free))
  | .index q i =>
    simp only [placeDropFree,Bool.and_eq_true] at free
    exact .index (wrapsPlace_refl q free.1) (.plain (wraps_refl i free.2)) ((wraps_refl i free.2).held i)
termination_by structural p
end

/-- An operand followed by the releases `rest`, when there are any, in a
second wrapper. -/
theorem inner_wraps {e e' : Expr} (w : Wraps e e') (rest : List Place) :
    WrapsInner e (if rest.isEmpty then e' else .withDrops (.withDrops e' [] [] []) [] [] rest) := by
  split
  · exact .plain w
  · exact .after _ w

mutual
/-- Elaborating an expression with no releases wraps it. -/
theorem elabExpr_wraps (ctx : Ctx) (top : Bool) (e : Expr) (after : List Place) (free : exprDropFree e = true) :
    Wraps e (elabExpr ctx top e after).out := by
  match e with
  | .call f args =>
    simp only [exprDropFree] at free
    simp only [elabExpr,Elaborated.opAt,Elaborated.op]
    exact .call (elabOps_wraps ctx args _ _ free)
  | .method p m args =>
    simp only [exprDropFree,Bool.and_eq_true] at free
    simp only [elabExpr,Elaborated.opAt,Elaborated.op]
    exact .method (elabPlace_wraps ctx p _ false free.1) (elabOps_wraps ctx args _ _ free.2)
  | .binary op a b =>
    simp only [exprDropFree,Bool.and_eq_true] at free
    simp only [elabExpr]
    split
    · rename_i logic
      simp only [Elaborated.op]
      exact .logic logic (elabExpr_wraps ctx false a _ free.1) (inner_wraps (elabExpr_wraps ctx false b _ free.2) _)
    · rename_i logic
      simp only [Bool.not_eq_true] at logic
      simp only [Elaborated.opAt,Elaborated.op]
      apply Wraps.arith logic
      · split
        · exact elabLate_wraps ctx a _ _ free.1
        · exact elabExpr_wraps ctx false a _ free.1
      · split
        · exact elabLate_wraps ctx b _ _ free.2
        · exact elabExpr_wraps ctx false b _ free.2
      · by_cases c : constInt (.binary op a b) = none
        · exact .inl c
        · right
          have ha : constInt a ≠ none := fun n => c (by simp [constInt,n])
          have hb : constInt b ≠ none := fun n => c (by cases op.arith <;> simp [constInt,n])
          apply drops_empty
          intro d m
          cases a <;> simp [constInt] at ha <;> cases b <;> simp [constInt] at hb <;>
            simp only [directArgs,lateValue,List.mem_cons,List.not_mem_nil,or_false] at m <;>
            rcases m with rfl | rfl <;> simp [directOf,locOperand,locSlots]
  | .unary op a =>
    simp only [exprDropFree] at free
    simp only [elabExpr,Elaborated.opAt,Elaborated.op]
    refine .unary (elabExpr_wraps ctx false a _ free) ?_
    by_cases c : constInt (.unary op a) = none
    · exact .inl c
    · right
      have ha : constInt a ≠ none := fun n => c (by cases op <;> simp [constInt,n])
      apply drops_empty
      intro d m
      cases a <;> simp [constInt] at ha <;>
        simp only [directArgs,lateValue,List.mem_cons,List.not_mem_nil,or_false] at m <;>
        subst m <;> simp [directOf,locOperand,locSlots]
  | .list t es =>
    simp only [exprDropFree] at free
    simp only [elabExpr]
    split
    · rename_i int
      rw [show t = .int by simpa using int]; exact .intList (elabOps_wraps ctx es _ _ free)
    · rename_i int
      simp only [Elaborated.opAt,Elaborated.op]
      exact .list (by simpa using int) (elabOps_wraps ctx es _ _ free)
  | .listInit u es =>
    simp only [exprDropFree] at free
    simp only [elabExpr,Elaborated.opAt,Elaborated.op]
    exact .listInit (elabOps_wraps ctx es _ _ free)
  | .copy p =>
    simp only [exprDropFree] at free
    simp only [elabExpr,Elaborated.opAt,Elaborated.op]
    exact .copy (elabPlace_wraps ctx p _ false free)
  | .temp x v =>
    simp only [exprDropFree] at free
    simp only [elabExpr]
    exact .temp (elabExpr_wraps ctx false v _ free)
  | .place p =>
    simp only [exprDropFree] at free
    simp only [elabExpr]
    exact .place (elabPlace_wraps ctx p _ false free)
  | .transfer p =>
    simp only [exprDropFree] at free
    simp only [elabExpr]
    exact .transfer (elabPlace_wraps ctx p _ false free)
  | .int k => exact .int k
  | .bool b => exact .bool b
  | .str t => exact .str t
  | .funRef f => exact .funRef f
  | .callValue t c args =>
    simp only [exprDropFree,Bool.and_eq_true] at free
    simp only [elabExpr,Elaborated.opAt,Elaborated.op]
    exact .callValue (elabExpr_wraps ctx false c _ free.1) (elabOps_wraps ctx args _ _ free.2)
  | .withDrops .. => simp [exprDropFree] at free
termination_by structural e

/-- Elaborating operands with no releases wraps each of them. -/
theorem elabOps_wraps (ctx : Ctx) (es : List Expr) (after held : List Place) (free : listDropFree es = true) :
    WrapsList es (elabOps ctx es after held).out := by
  match es with
  | [] => exact .nil
  | e :: rest =>
    simp only [listDropFree,Bool.and_eq_true] at free
    simp only [elabOps]
    apply WrapsList.cons
    · split
      · exact elabLate_wraps ctx e _ _ free.1
      · split
        · exact elabLate_wraps ctx e _ _ free.1
        · exact elabExpr_wraps ctx false e _ free.1
    · exact elabOps_wraps ctx rest _ _ free.2
termination_by structural es

/-- Elaborating an operand read late, a subscript or a literal, with no
releases wraps it. -/
theorem elabLate_wraps (ctx : Ctx) (e : Expr) (after held : List Place) (free : exprDropFree e = true) :
    Wraps e (elabLate ctx e after held).out := by
  match e with
  | .call f args =>
    simp only [exprDropFree] at free
    simp only [elabLate,Elaborated.opAt,Elaborated.op]
    exact .call (elabOps_wraps ctx args _ _ free)
  | .list t es =>
    simp only [exprDropFree] at free
    simp only [elabLate]
    split
    · rename_i int
      rw [show t = .int by simpa using int]; exact .intList (elabOps_wraps ctx es _ _ free)
    · rename_i int
      simp only [Elaborated.opAt,Elaborated.op]
      exact .list (by simpa using int) (elabOps_wraps ctx es _ _ free)
  | .method .. | .binary .. | .unary .. | .listInit .. | .copy _ | .int _ | .bool _
    | .str _ | .place _ | .transfer _ | .withDrops .. | .temp .. | .funRef _ | .callValue .. =>
    simp only [elabLate]
    exact wraps_refl _ free
termination_by structural e

/-- Elaborating a place with no releases wraps it, whether or not the
releases of its last index are deferred. -/
theorem elabPlace_wraps (ctx : Ctx) (p : Place) (after : List Place) (defer : Bool)
    (free : placeDropFree p = true) : WrapsPlace p (elabPlace ctx p after defer).1 := by
  match p with
  | .var x => exact .var x
  | .field q f =>
    simp only [placeDropFree] at free
    simp only [elabPlace]
    exact .field f (elabPlace_wraps ctx q _ false free)
  | .transferred q =>
    simp only [placeDropFree] at free
    simp only [elabPlace]
    exact .transferred (elabPlace_wraps ctx q _ false free)
  | .index q e =>
    simp only [placeDropFree, Bool.and_eq_true] at free
    simp only [elabPlace]
    let keep := union after (ctx.sl.of q)
    let temps := (tempsIn e).reverse
    let owned := union ctx.owned temps
    let i := elabExpr { ctx with owned, indexOwned := true } true e keep
    let due := diff temps i.dropped
    have w : Wraps e i.out := elabExpr_wraps _ _ e _ free.2
    have inner : WrapsInner e (indexExpr ctx e keep true i.out due defer) :=
      indexExpr_wraps ctx e keep true i.out due defer w
    have held : IndexHeld e (indexExpr ctx e keep true i.out due defer) :=
      indexExpr_held ctx e keep true i.out due defer w (by
        intro s hs
        simp only [due, diff, temps, List.mem_filter, List.mem_reverse] at hs
        exact hs.1)
    split
    · exact .index (elabPlace_wraps ctx q _ false free.1) inner held
    · exact .index (elabPlace_wraps ctx q _ false free.1) inner held
termination_by structural p
end

end MojoGrimoire.Check.TypeCleanup
