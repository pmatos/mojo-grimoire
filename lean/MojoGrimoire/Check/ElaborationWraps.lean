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
chose.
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
  | .funRef _ => true
  | .callValue _ c args => exprDropFree c && listDropFree args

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
of `and` and `or`. A place read that is an assigned index releases the
slots whose last use it is (`indexEarly`) once it is read, in a single
wrapper before the subscript. -/
inductive WrapsInner : Expr → Expr → Prop
  | plain {e e' : Expr} : Wraps e e' → WrapsInner e e'
  | after {e e' : Expr} (due : List Place) : Wraps e e' →
      WrapsInner e (.withDrops (.withDrops e' [] [] []) [] [] due)
  | placeDrops {p q : Place} (pre : List Place) : WrapsPlace p q →
      WrapsInner (.place p) (.withDrops (.place q) pre [] [])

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
  | funRef (f : Name) : Wraps (.funRef f) (.funRef f)
  | callValue {t : Ty} {c c' : Expr} {args args' : List Expr} {pre early post : List Place} :
      Wraps c c' → WrapsList args args' →
      Wraps (.callValue t c args) (withDropsOf (.callValue t c' args') pre early post)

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
  cases top <;> simp [splitPost,diff,outerOnly]

/-- A wrapping is never itself a second wrapper. -/
theorem Wraps.held {e e' : Expr} (w : Wraps e e') (i : Expr) : IndexHeld i e' := by
  intro x due h
  cases w <;> (try unfold withDropsOf at h) <;> (try split at h) <;> simp at h

end MojoGrimoire.Check.TypeCleanup
