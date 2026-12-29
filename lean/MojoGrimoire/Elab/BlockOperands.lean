import MojoGrimoire.Elab.LiveLayers
import MojoGrimoire.Elab.Statements

/-!
For operations whose operands cannot themselves destroy a slot there is
no need to construct the live list at the load. Only the two ordered
groups of deaths are observable. The enclosing statement can therefore
supply a membership query even when many slots are live.
-/

namespace MojoGrimoire.Elab.BlockPlan

open MojoGrimoire.Core MojoGrimoire.Check LiveLayers

local instance : LawfulBEq Place :=
  {eq_of_beq := (Place.beq_iff _ _).mp, rfl := (Place.beq_iff _ _).mpr rfl}

/-- Ordered slots and membership may be demanded separately. -/
structure Input where
  has : Place → Counted Bool
  read : Unit → Counted (List Place)

def Input.Correct (a : Input) (ps : List Place) : Prop :=
  (∀ p, (a.has p).value = ps.contains p) ∧ (a.read ()).value = ps

def input (l : Live) : Input := ⟨member l.marks, fun _ => l.read⟩

theorem input_correct {l : Live} {ps : List Place} (h : l.Correct ps) :
    (input l).Correct ps := ⟨h.2, h.read_eq⟩

def Input.minus (a : Input) (ps : List Place) : Counted (List Place) :=
  Counted.filter (fun p =>
    let hit := a.has p
    ⟨!hit.value, hit.work⟩) ps

theorem Input.Correct.minus_eq {a : Input} {ps : List Place} (h : a.Correct ps) (xs : List Place) :
    (a.minus xs).value = diff xs ps := by
  simp only [Input.minus, Counted.filter_value, h.1 _, diff]

/-- At a load, a reference keeps the slot that a value operand also reads.
Afterwards, select all dying occurrences in destruction order. -/
def ends (i : OwnedIndex) (a : Input) (direct : List (List Place × Bool)) :
    Counted (List Place × List Place) :=
  let refs := OperandDeaths.byRef [] direct
  let vals := OperandDeaths.byVal [] direct
  let read := a.minus vals.value
  let now := Counted.outside refs.value read.value
  let mine := Counted.filter i.contains now.value
  let pre := OwnedIndex.outer mine.value
  let gone := a.minus refs.value
  let chosen := i.select gone.value
  let post := OwnedIndex.outer chosen.value
  ⟨(pre.value, post.value), refs.work + vals.work + read.work + now.work + mine.work +
    pre.work + gone.work + chosen.work + post.work⟩

variable {i : OwnedIndex} {ctx : Ctx} {a : Input} {ps : List Place}

theorem ends_eq {owned : List Place} (hi : i.Correct owned) (ha : a.Correct ps)
    (direct : List (List Place × Bool)) :
    (ends i a direct).value =
      ((opDrops owned direct ps).1, (opDrops owned direct ps).2.1) := by
  simp only [ends, OperandDeaths.byRef_value, OperandDeaths.byVal_value, ha.minus_eq,
    Counted.outside_value, Counted.filter_value, hi.contains, hi.select, OwnedIndex.outer_value, opDrops]
  generalize (direct.filter (!·.2)).foldl (fun acc d => union acc d.1) [] = refs
  generalize (direct.filter (·.2)).foldl (fun acc d => union (diff acc d.1) d.1) [] = vals
  refine Prod.ext (congrArg outerOnly ?_) (congrArg outerOnly ?_)
  · simp only [diff, List.filter_filter, contains_union]
    apply List.filter_congr
    intro p _
    cases ps.contains p <;> cases refs.contains p <;> cases owned.contains p <;> rfl
  · exact List.filter_congr fun p _ => contains_diff refs ps p

/-- A path without an evaluated index or dereference. -/
def path : Place → Bool
  | .var _ => true
  | .field p _ | .transferred p => path p
  | _ => false

theorem path_eq (ctx : Ctx) (p : Place) (h : path p) (ps : List Place) :
    elabPlaceSum ctx p ps false = (⟨p, [], [], []⟩, []) := by
  induction p using path.induct with
  | case1 => rfl
  | case2 _ _ ih | case3 _ ih => simp only [elabPlaceSum, ih h]
  | case4 p _ _ _ => cases p <;> grind [path]

/-- Values whose evaluation is independent of the following live slots. -/
def leaf : Expr → Bool
  | .place p | .transfer p => path p
  | .int _ | .num _ | .bool _ | .str _ | .funRef _ => true
  | _ => false

theorem leaf_eq (ctx : Ctx) (e : Expr) (h : leaf e) (top : Bool) (ps : List Place) :
    elabExpr ctx top e ps = elabExpr ctx top e [] := by
  cases e with
  | place p | transfer p => simp only [elabExpr, path_eq ctx p h]
  | _ => first | contradiction | rfl

theorem leaf_print (ctx : Ctx) (e : Expr) (h : leaf e) (ps : List Place) :
    (elabExpr ctx false e ps).out = e := by
  cases e with
  | place p | transfer p => simp only [elabExpr, path_eq ctx p h]
  | _ => first | contradiction | rfl

theorem leaf_flags (prog : Program) (e : Expr) (h : leaf e) :
    lateValue prog e = false ∧ wrapLiteral e = false ∧ isGetter prog e = false := by
  cases e <;> first | contradiction | exact ⟨rfl, rfl, rfl⟩

/-- A place read by value with several possible origins follows the
order of ownership. A transfer has its ordinary location slots. -/
def operand (ctx : Ctx) (i : OwnedIndex) (e : Expr) (m : Bool) : Counted (List Place × Bool) :=
  let slots := locSlots ctx.prog ctx.sl ctx.env e
  if m && (!isPlace e || slots.length > 1) then
    let sel := i.select slots
    ⟨(sel.value, m), sel.work + slots.length + 1⟩
  else ⟨(slots, m), slots.length + 1⟩

theorem operand_eq (hi : i.Correct ctx.owned) (e : Expr) (h : leaf e) (m : Bool) :
    (operand ctx i e m).value = directOf ctx e m := by
  cases e <;> first | contradiction | cases m <;>
    simp only [operand, isPlace, directOf, locOperand, locSlots, hi.select, Bool.true_and,
      Bool.false_and, Bool.true_or, Bool.false_or, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ite_false, ite_true] <;> split <;> split <;> first | contradiction | rfl

def compared (ctx : Ctx) (i : OwnedIndex) : List Expr → List Bool → Counted (List (List Place × Bool))
  | [], _ => ⟨[], 0⟩
  | e :: es, ms =>
    let tail := compared ctx i es ms.tail
    let one := operand ctx i e (ms.headD false)
    ⟨one.value :: tail.value, one.work + tail.work + 1⟩

theorem compared_eq (hi : i.Correct ctx.owned) (es : List Expr) (ms : List Bool)
    (h : ∀ e ∈ es, leaf e) :
    (compared ctx i es ms).value = directArgs ctx es ms := by
  induction es generalizing ms with
  | nil => rfl
  | cons e es ih =>
    have he := h e List.mem_cons_self
    have ht := ih ms.tail fun x hx => h x (List.mem_cons_of_mem _ hx)
    rw [directArgs]
    · simp only [compared, operand_eq hi e he, ht, (leaf_flags ctx.prog e he).1,
        Bool.false_eq_true, ite_false]
    · intro x y bad
      subst e
      contradiction

/-- An operation with immediate operands needs just its two release groups. -/
def binary (ctx : Ctx) (i : OwnedIndex) (a : Input) (top : Bool) (op : BinOp) (x y : Expr) :
    Counted (Elaborated Expr) :=
  let mode := fun e => ((refSlots ctx.prog ctx.sl ctx.env e).2.bind (seqCompare op)).isNone
  let es := [x, y]
  let direct := compared ctx i (es.filter (!looksOnly ctx ·))
    ((es.zip [mode x, mode y]).filterMap fun (e, m) => if looksOnly ctx e then none else some m)
  let d := ends i a direct.value
  let l := elabExpr ctx false x []
  let r := elabExpr ctx false y []
  ⟨.opAt ctx top (.binary op x y) (.binary op l.out r.out) (union l.uses r.uses)
    d.value.1 d.value.2 (l.dropped ++ r.dropped) (union l.transferred r.transferred),
    direct.work + d.work⟩

theorem binary_eq (hi : i.Correct ctx.owned) (ha : a.Correct ps) (top : Bool)
    (op : BinOp) (x y : Expr) (hx : leaf x) (hy : leaf y)
    (hs : shortCircuit op x = false) (hb : (op == .and || op == .or) = false) :
    (binary ctx i a top op x y).value = elabExpr ctx top (.binary op x y) ps := by
  have all : ∀ e ∈ [x,y].filter (!looksOnly ctx ·), leaf e := by
    intro e he
    rcases List.mem_cons.mp (List.mem_filter.mp he).1 with rfl | h
    · exact hx
    · rw [List.mem_singleton.mp h]; exact hy
  obtain ⟨lx, wx, _⟩ := leaf_flags ctx.prog x hx
  obtain ⟨ly, wy, _⟩ := leaf_flags ctx.prog y hy
  simp only [binary, compared_eq hi _ _ all, ends_eq hi ha, elabExpr, comparedArgs,
    hs, hb, lx, wx, ly, wy, Bool.false_eq_true, ite_false]
  rw [leaf_eq ctx x hx false (union _ _), leaf_eq ctx y hy false (union _ _)]

/-- An immediate argument has no getter to write back. -/
theorem backs_eq (ctx : Ctx) (es : List Expr) (prms : List Param) (h : es.all leaf) :
    backUses (backReads ctx es prms) = [] := by
  induction es generalizing prms with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨hl, ht⟩ := Bool.and_eq_true_iff.mp h
    cases prms with
    | nil => rfl
    | cons p prms =>
      rw [backReads]
      simp only [backArg, (leaf_flags ctx.prog e hl).2.2, Bool.and_false, Bool.false_and,
        Bool.false_eq_true, ite_false]
      exact ih prms ht

/-- Neither the slots live after the call nor the slots live when the
arguments are loaded affect evaluation inside immediate arguments. -/
theorem immediate_eq (ctx : Ctx) (es : List Expr) (h : es.all leaf) (after held : List Place)
    (copies : List (List Place)) (order : OperandOrder) (backs : List (Option (List Place)))
    (live : List Place) (turns : List Bool) :
    elabOps ctx es after held copies order backs live turns =
      elabOps ctx es [] held copies order backs [] turns := by
  induction es generalizing held copies order backs turns with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨hl, ht⟩ := Bool.and_eq_true_iff.mp h
    have late (ps ks ds : List Place) :
        elabLate ctx.plain e ps ks ds = ⟨e, uses ctx.plain.sl e, droppedIn e, transferredIn ctx.plain e⟩ := by
      cases e <;> first | contradiction | rfl
    simp only [elabOps, (leaf_flags ctx.prog e hl).2.2, Bool.false_eq_true, ite_false,
      ih ht, late, leaf_eq _ e hl]

def call (ctx : Ctx) (i : OwnedIndex) (a : Input) (top : Bool) (f : Name) (args : List Expr) :
    Counted (Elaborated Expr) :=
  let e := Expr.call f args
  let prms := callParams ctx.prog f
  let direct := compared ctx i args (callModes ctx.prog f)
  let d := ends i a (direct.value ++ mutHeld ctx args prms)
  let gone := match callSig ctx.prog f with
    | .ok sig => transferredArgs ctx.sl false sig.params args
    | .error _ => []
  let pre := copiesFirst ctx e args (diff d.value.1 gone)
  let copies := copyDrops ctx e args pre
  let r := elabOps ctx args [] [] copies (refFirst ctx e args (operandOrder f))
    (backLive [] (backReads ctx args prms)) [] (calledArgs ctx.prog f args)
  ⟨.opAt ctx (top && !writesBack ctx.prog args prms) e (.call f r.out) r.uses
    (diff pre copies.flatten) (diff d.value.2 gone) r.dropped (union gone r.transferred),
    direct.work + d.work + args.length + 1⟩

theorem call_eq (hi : i.Correct ctx.owned) (ha : a.Correct ps) (top : Bool)
    (f : Name) (args : List Expr) (h : args.all leaf) :
    (call ctx i a top f args).value = elabExpr ctx top (.call f args) ps := by
  have empty : union ps [] = ps := by simp [union]
  simp only [call, compared_eq hi _ _ (List.all_eq_true.mp h), ends_eq hi ha,
    elabExpr, backs_eq ctx args _ h, empty]
  rw [immediate_eq ctx args h (union _ _) _ _ _ _ ps]
  rfl

def value (ctx : Ctx) (i : OwnedIndex) (a : Input) (top : Bool) (e : Expr) :
    Counted (Elaborated Expr) :=
  let slow : Unit → Counted (Elaborated Expr) := fun _ =>
    let full := a.read ()
    ⟨elabExpr ctx top e full.value, full.work + i.size⟩
  match e with
  | .call f args => if args.all leaf then call ctx i a top f args else slow ()
  | .binary op x y =>
    if leaf x && leaf y && !shortCircuit op x && !(op == .and || op == .or) then
      binary ctx i a top op x y
    else slow ()
  | _ => if leaf e then ⟨elabExpr ctx top e [], 1⟩ else slow ()

theorem value_eq (hi : i.Correct ctx.owned) (ha : a.Correct ps) (top : Bool) (e : Expr) :
    (value ctx i a top e).value = elabExpr ctx top e ps := by
  unfold value
  split
  · split
    · next h => exact call_eq hi ha _ _ _ h
    · simp only [ha.2]
  · split
    · next h =>
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      exact binary_eq hi ha _ _ _ _ h.1.1.1 h.1.1.2 h.1.2 h.2
    · simp only [ha.2]
  · split
    · next h => exact (leaf_eq _ _ h _ _).symm
    · simp only [ha.2]

end MojoGrimoire.Elab.BlockPlan
