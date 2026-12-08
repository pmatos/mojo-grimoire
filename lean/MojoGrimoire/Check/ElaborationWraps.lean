import MojoGrimoire.Elab.Operations

/-!
Where the second pass of elaboration puts its releases. That pass takes an
expression with no releases and wraps some of its operations in
`withDrops`: each call, method call, operator, list literal other than one
of `Int`s, `List[u](…)` and explicit copy, with its own schedule. The right operand of `and` and
`or`, and an index, may carry the releases due after them in a second,
outer wrapper. Nothing else changes: places, transfers, literals and
hidden cells keep their form, and so do the receiver and the indices of a
place, but for the wrappers inside the indices. `Wraps e e'` relates an
expression to such a wrapping of it, so that a result about the elaborated
form needs to know only where releases may be, not which ones elaboration
chose. `elabExpr_wraps` shows that elaboration gives one.
-/

namespace MojoGrimoire.Check.TypeCleanup

open MojoGrimoire.Core MojoGrimoire.Elab

mutual
/-- The place `p` holds no `withDrops` in its indices. -/
def placeDropFree : Place → Bool
  | .var _ => true
  | .field p _ | .transferred p => placeDropFree p
  | .index p i => placeDropFree p && exprDropFree i

/-- The expression `e` holds no `withDrops`. -/
def exprDropFree : Expr → Bool
  | .int _ | .bool _ | .str _ => true
  | .place p | .transfer p | .copy p => placeDropFree p
  | .call _ args | .list _ args | .listInit _ args => listDropFree args
  | .method p _ args => placeDropFree p && listDropFree args
  | .unary _ a | .temp _ a => exprDropFree a
  | .binary _ a b => exprDropFree a && exprDropFree b
  | .withDrops .. => false

/-- The expressions `es` hold no `withDrops`. -/
def listDropFree : List Expr → Bool
  | [] => true
  | e :: es => exprDropFree e && listDropFree es
end

/-- The second wrapper around a wrapping `j` of an index `i` releases the
hidden cells made inside the index, so the index holds one. -/
def IndexHeld (i j : Expr) : Prop :=
  ∀ e due, j = .withDrops (.withDrops e [] [] []) [] [] due → tempsIn i ≠ []

mutual
/-- The place `q` is the place `p` with releases in its indices. -/
inductive WrapsPlace : Place → Place → Prop
  | var (x : Name) : WrapsPlace (.var x) (.var x)
  | field {p q : Place} (f : Name) : WrapsPlace p q → WrapsPlace (.field p f) (.field q f)
  | transferred {p q : Place} : WrapsPlace p q → WrapsPlace (.transferred p) (.transferred q)
  | index {p q : Place} {i j : Expr} : WrapsPlace p q → WrapsInner i j → IndexHeld i j →
      WrapsPlace (.index p i) (.index q j)

/-- The operand `e'` is `e` with releases, and possibly the releases `due`
after it, in a second wrapper around it: an index, or the right operand
of `and` and `or`. -/
inductive WrapsInner : Expr → Expr → Prop
  | plain {e e' : Expr} : Wraps e e' → WrapsInner e e'
  | after {e e' : Expr} (due : List Place) : Wraps e e' →
      WrapsInner e (.withDrops (.withDrops e' [] [] []) [] [] due)

/-- The expression `e'` is `e` with releases around its operations. -/
inductive Wraps : Expr → Expr → Prop
  | int (k : Int) : Wraps (.int k) (.int k)
  | bool (b : Bool) : Wraps (.bool b) (.bool b)
  | str (t : String) : Wraps (.str t) (.str t)
  | place {p q : Place} : WrapsPlace p q → Wraps (.place p) (.place q)
  | transfer {p q : Place} : WrapsPlace p q → Wraps (.transfer p) (.transfer q)
  | copy {p q : Place} {pre early post : List Place} : WrapsPlace p q →
      Wraps (.copy p) (withDropsOf (.copy q) pre early post)
  | call {f : Name} {args args' : List Expr} {pre early post : List Place} : WrapsList args args' →
      Wraps (.call f args) (withDropsOf (.call f args') pre early post)
  | method {p q : Place} {m : Name} {args args' : List Expr} {pre early post : List Place} :
      WrapsPlace p q → WrapsList args args' →
      Wraps (.method p m args) (withDropsOf (.method q m args') pre early post)
  | unary {op : UnOp} {a a' : Expr} {pre early post : List Place} : Wraps a a' →
      constInt (.unary op a) = none ∨ pre ++ early ++ post = [] →
      Wraps (.unary op a) (withDropsOf (.unary op a') pre early post)
  | arith {op : BinOp} {a a' b b' : Expr} {pre early post : List Place} :
      (op == .and || op == .or) = false → Wraps a a' → Wraps b b' →
      constInt (.binary op a b) = none ∨ pre ++ early ++ post = [] →
      Wraps (.binary op a b) (withDropsOf (.binary op a' b') pre early post)
  | logic {op : BinOp} {a a' b b' : Expr} {pre post : List Place} :
      (op == .and || op == .or) = true → Wraps a a' → WrapsInner b b' →
      Wraps (.binary op a b) (withDropsOf (.binary op a' b') pre [] post)
  | intList {es es' : List Expr} : WrapsList es es' → Wraps (.list .int es) (.list .int es')
  | list {t : Ty} {es es' : List Expr} {pre early post : List Place} : (t == .int) = false →
      WrapsList es es' → Wraps (.list t es) (withDropsOf (.list t es') pre early post)
  | listInit {u : Ty} {es es' : List Expr} {pre early post : List Place} : WrapsList es es' →
      Wraps (.listInit u es) (withDropsOf (.listInit u es') pre early post)
  | temp {x : Name} {v v' : Expr} : Wraps v v' → Wraps (.temp x v) (.temp x v')

/-- The operands `es'` are `es` with releases, one by one. -/
inductive WrapsList : List Expr → List Expr → Prop
  | nil : WrapsList [] []
  | cons {e e' : Expr} {es es' : List Expr} : Wraps e e' → WrapsList es es' → WrapsList (e :: es) (e' :: es')
end

theorem fold_empty (ds : List (List Place × Bool)) (h : ∀ d ∈ ds, d.1 = []) :
    ds.foldl (fun acc d => union acc d.1) [] = [] := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.foldl_cons]
    rw [h d (by simp)]
    exact ih fun x m => h x (by simp [m])

/-- An operation whose operands use no place directly releases nothing
around it. -/
theorem drops_empty (ctx : Ctx) (top : Bool) (keep : List Place) (f : Place → Bool) (after : List Place)
    (ds : List (List Place × Bool)) (h : ∀ d ∈ ds, d.1 = []) :
    (opDrops ctx.owned ds after).1 ++ (splitPost ctx (if top then diff (opDrops ctx.owned ds after).2.1 keep
      else (opDrops ctx.owned ds after).2.1)).1 ++
      (if top then (splitPost ctx (if top then diff (opDrops ctx.owned ds after).2.1 keep
        else (opDrops ctx.owned ds after).2.1)).2.filter f
        else (splitPost ctx (if top then diff (opDrops ctx.owned ds after).2.1 keep
          else (opDrops ctx.owned ds after).2.1)).2) = [] := by
  have byRef := fold_empty (ds.filter (!·.2)) fun d m => h d (List.mem_filter.mp m).1
  have byVal := fold_empty (ds.filter (·.2)) fun d m => h d (List.mem_filter.mp m).1
  simp only [opDrops,byRef,byVal]
  cases top <;> simp [splitPost,diff]

/-- A wrapping is never itself a second wrapper. -/
theorem Wraps.held {e e' : Expr} (w : Wraps e e') (i : Expr) : IndexHeld i e' := by
  intro x due h
  cases w <;> (try unfold withDropsOf at h) <;> (try split at h) <;> simp at h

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
      · split <;> exact elabExpr_wraps ctx false e _ free.1
    · exact elabOps_wraps ctx rest _ _ free.2
termination_by structural es

/-- Elaborating a subscript read late with no releases wraps it. -/
theorem elabLate_wraps (ctx : Ctx) (e : Expr) (after held : List Place) (free : exprDropFree e = true) :
    Wraps e (elabLate ctx e after held).out := by
  match e with
  | .call f args =>
    simp only [exprDropFree] at free
    simp only [elabLate,Elaborated.opAt,Elaborated.op]
    exact .call (elabOps_wraps ctx args _ _ free)
  | .method .. | .binary .. | .unary .. | .list .. | .listInit .. | .copy _ | .int _ | .bool _
    | .str _ | .place _ | .transfer _ | .withDrops .. | .temp .. =>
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
  | .index q i =>
    simp only [placeDropFree,Bool.and_eq_true] at free
    simp only [elabPlace]
    split
    · exact .index (elabPlace_wraps ctx q _ false free.1) (.plain (elabExpr_wraps _ true i _ free.2))
        ((elabExpr_wraps _ true i _ free.2).held i)
    · split
      · exact .index (elabPlace_wraps ctx q _ false free.1) (.plain (elabExpr_wraps _ true i _ free.2))
          ((elabExpr_wraps _ true i _ free.2).held i)
      · rename_i due
        refine .index (elabPlace_wraps ctx q _ false free.1) (.after _ (elabExpr_wraps _ true i _ free.2))
          fun _ _ _ none => due ?_
        simp [none,diff]
termination_by structural p
end

end MojoGrimoire.Check.TypeCleanup
