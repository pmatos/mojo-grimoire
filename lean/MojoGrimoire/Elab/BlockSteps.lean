import MojoGrimoire.Elab.BlockStores

/-!
Straight-line steps with a shared ownership index and a live continuation.
Without assigned parts, a declaration or store simply removes the slots
it defines before adding its uses. A binding, discard or print only adds
uses. Other steps can read the continuation in full and start again.
-/

namespace MojoGrimoire.Elab.BlockPlan

open MojoGrimoire.Core MojoGrimoire.Check LiveLayers

variable {i : OwnedIndex} {ctx : Ctx} {l : Live} {ps : List Place}

/-- Reading a plain operand at a print does not itself destroy anything. -/
theorem print_eq (ctx : Ctx) (args : List Expr) (h : args.all leaf) (after : List Place) :
    elabPrintArgs ctx args after = args := by
  have ops (live : List Place) (es : List Expr) (he : es.all leaf) : elabPrintOps ctx args live es = es := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      obtain ⟨hl, ht⟩ := Bool.and_eq_true_iff.mp he
      obtain ⟨_, hw, hg⟩ := leaf_flags ctx.prog e hl
      simp only [elabPrintOps, hg, hw, Bool.false_eq_true, ite_false, leaf_print ctx e hl, ih ht]
  exact ops _ args h

/-- Turn an ordinary step back into a live continuation. -/
def pack (pair : List Place × List Stmt) : Counted (Live × List Stmt) :=
  let saved := start pair.1
  ⟨(saved.value, pair.2), saved.work⟩

def Agrees (result : Counted (Live × List Stmt)) (ordinary : List Place × List Stmt) : Prop :=
  result.value.1.Correct ordinary.1 ∧ result.value.2 = ordinary.2

theorem pack_eq (pair : List Place × List Stmt) : Agrees (pack pair) pair :=
  ⟨start_correct _, rfl⟩

/-- Add one layer and the explicit statement. -/
def push (l : Live) (used killed : List Place) (out : Counted (List Stmt)) :
    Counted (Live × List Stmt) :=
  let entry := l.step used killed
  ⟨(entry.value, out.value), entry.work + out.work⟩

theorem push_eq (hl : l.Correct ps) (used killed : List Place) (out : Counted (List Stmt))
    (pair : List Place × List Stmt) (live : union used (diff ps killed) = pair.1)
    (code : out.value = pair.2) : Agrees (push l used killed out) pair :=
  ⟨live ▸ hl.step used killed, code⟩

/-- Emit a statement followed by the groups of slots whose last use it was. -/
def finish (ctx : Ctx) (i : OwnedIndex) (l : Live) (s out : Stmt)
    (used inner hold : List Place) (work : Nat) : Counted (List Stmt) :=
  let d := ending ctx.sl s (input l) used inner
  let r := release i [hold] d.value (partlyMoved ctx s).contains
  ⟨out :: r.value, work + d.work + r.work⟩

theorem finish_eq (hi : i.Correct ctx.owned) (hl : l.Correct ps) (s out : Stmt)
    (inner hold : List Place) (work : Nat) :
    (finish ctx i l s out (usesStmt ctx.sl s) inner hold work).value =
      out :: dropsAfter ctx [hold] (dying ctx.sl s inner ps) (partlyMoved ctx s).contains := by
  simp only [finish, ending_eq (input_correct hl), release_eq (ctx := ctx) hi]

def ordinary (ctx : Ctx) (i : OwnedIndex) (l : Live) (s : Stmt) : Counted (Live × List Stmt) :=
  let full := l.read
  let r := pack (elabStmtLive ctx s full.value)
  ⟨r.value, full.work + r.work + i.size⟩

theorem ordinary_eq (ctx : Ctx) (i : OwnedIndex) (hl : l.Correct ps) (s : Stmt) :
    Agrees (ordinary ctx i l s) (elabStmtLive ctx s ps) := by
  simp only [ordinary, hl.read_eq]
  exact pack_eq _

def straight (ctx : Ctx) (i : OwnedIndex) (l : Live) (s : Stmt) : Counted (Live × List Stmt) :=
  match s with
  | .decl x t (some e) =>
    let v := value (ctx.valueOf e) i (input l) (x != "_" || returnsRef ctx.prog ctx.env e) e
    let hold := kept ctx i e
    let used := Quick.plus v.value.uses (ctx.sl.pointed t)
    push l used.value [.var x] (finish ctx i l s (.decl x t (some v.value.out)) used.value
      (v.value.dropped ++ consumedIn ctx e) (if x == "_" || isPointer t then [] else hold.value)
      (v.work + hold.work + used.work))
  | .decl x _ none => push l (usesStmt ctx.sl s) [.var x] ⟨[s], 1⟩
  | .refDecl x e =>
    let v := value ctx.bound i (input l) true e
    let used := Quick.statement ctx.sl s
    push l used.value [] (finish ctx i l s (.refDecl x v.value.out) used.value
      (v.value.dropped ++ consumedIn ctx e) [] (v.work + used.work))
  | .assign (.var x) e =>
    push l (usesStmt ctx.sl s) (defs ctx.sl s) (store ctx i (input l) x e)
  | .discard e =>
    let top := returnsRef ctx.prog ctx.env e || !(pointedBy ctx.prog ctx.sl ctx.env e).isEmpty
    let v := value ctx i (input l) top e
    let used := Quick.statement ctx.sl s
    push l used.value [] (finish ctx i l s (.discard v.value.out) used.value
      (v.value.dropped ++ consumedIn ctx e) [] (v.work + used.work))
  | .print args =>
    let used := Quick.statement ctx.sl s
    let printed : Counted (List Expr × Live) :=
      if args.all leaf then ⟨(args, l), args.length⟩ else
        -- Reuse the ordered slots so earlier prints never reread these layers.
        let full := l.read
        let saved := start full.value
        ⟨(elabPrintArgs ctx args full.value, saved.value), full.work + saved.work + i.size⟩
    let (out, after) := printed.value
    push after used.value [] (finish ctx i after s (.print out) used.value
      (droppedList out ++ consumedList ctx args) [] (printed.work + used.work))
  | _ => ordinary ctx i l s

theorem held_none (sl : Slots) (h : sl.parts = []) (u a d : List Place) :
    withHeld sl u a d = u := by simp only [withHeld, heldBy, h, List.filter_nil, union_empty]

theorem retained_decl (sl : Slots) (h : sl.parts = []) (x : Name) (t : Ty) (e : Expr)
    (mw ps : List Place) : retained sl mw ps (.decl x t (some e)) = [] := by
  simp [retained, defs, Slots.partsUnder, h, splitPlace]

/-- A bare declaration is passed through verbatim by the block. -/
def emitted (s : Stmt) (r : List Place × List Stmt) : List Place × List Stmt :=
  (r.1, if bareDecl s then [s] else r.2)

theorem straight_eq (hi : i.Correct ctx.owned) (hl : l.Correct ps) (h : ctx.sl.parts = [])
    (s : Stmt) :
    Agrees (straight ctx i l s) (emitted s (elabStmtLive ctx s ps)) := by
  have ha := input_correct hl
  cases s with
  | decl x t init =>
    cases init with
    | none =>
      simp only [straight]
      apply push_eq hl
      · simp only [emitted, elabStmtLive, liveStmt, held_none _ h, usesStmt, Slots.partsUnder, h, List.filter_nil]
      · rfl
    | some e =>
      have used : (Quick.plus (value (ctx.valueOf e) i (input l)
          (x != "_" || returnsRef ctx.prog ctx.env e) e).value.uses (ctx.sl.pointed t)).value =
          usesStmt ctx.sl (.decl x t (some e)) := by
        rw [Quick.plus_value, value_eq (ctx := ctx.valueOf e) hi ha, elabExpr_uses]
        rfl
      simp only [straight, used]
      apply push_eq hl
      · simp only [emitted, elabStmtLive, liveStmt, held_none _ h, usesStmt, Slots.partsUnder, h, List.filter_nil]
      · simp only [emitted, bareDecl, Bool.false_eq_true, ite_false, elabStmtLive,
          finish_eq hi hl, value_eq (ctx := ctx.valueOf e) hi ha, kept_eq hi, retained_decl _ h,
          diff_empty, Option.map_some, Option.getD_some]
  | assign p e =>
    cases p with
    | var x =>
      simp only [straight]
      apply push_eq hl
      · simp only [emitted, elabStmtLive, liveStmt, held_none _ h, usesStmt, defs, heldBy,
          h, List.filter_nil, union_group_places]
        cases ctx.sl.isSlot (.var x) <;> simp [union_empty, diff_empty, union_group_places]
      · exact store_eq hi ha h x e
    | _ => exact ordinary_eq ctx i hl _
  | refDecl x e =>
    simp only [straight, Quick.statement_value]
    apply push_eq hl
    · simp only [emitted, elabStmtLive, liveStmt, held_none _ h, usesStmt, diff_empty]
    · simp only [emitted, bareDecl, Bool.false_eq_true, ite_false, elabStmtLive, finish_eq hi hl,
        value_eq (ctx := ctx.bound) hi ha, retained, defs, List.filter_nil, diff_empty]
  | discard e =>
    simp only [straight, Quick.statement_value]
    apply push_eq hl
    · simp only [emitted, elabStmtLive, liveStmt, held_none _ h, usesStmt, diff_empty]
    · simp only [emitted, bareDecl, Bool.false_eq_true, ite_false, elabStmtLive, finish_eq hi hl,
        value_eq hi ha, retained, defs, List.filter_nil, diff_empty]
  | print args =>
    simp only [straight, Quick.statement_value, hl.read_eq]
    split
    · next hp =>
      apply push_eq hl
      · simp only [emitted, elabStmtLive, liveStmt, held_none _ h, usesStmt, diff_empty]
      · simp only [emitted, bareDecl, Bool.false_eq_true, ite_false, elabStmtLive, finish_eq hi hl,
          print_eq ctx args hp, retained, defs, List.filter_nil, diff_empty]
    · apply push_eq (start_correct ps)
      · simp only [emitted, elabStmtLive, liveStmt, held_none _ h, usesStmt, diff_empty]
      · simp only [emitted, bareDecl, Bool.false_eq_true, ite_false, elabStmtLive,
          finish_eq hi (start_correct ps), retained, defs, List.filter_nil, diff_empty]
  | _ => exact ordinary_eq ctx i hl _

end MojoGrimoire.Elab.BlockPlan
