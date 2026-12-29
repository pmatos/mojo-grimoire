import MojoGrimoire.Elab.CallPlan
import MojoGrimoire.Elab.Quick.Calls
import MojoGrimoire.Elab.Quick.Lists

/-!
Run the shared expression plan on calls, operators and temporary
bindings. The ordinary rules remain the reference for every result and
handle operations with short-circuiting or delayed operands directly.
-/

namespace MojoGrimoire.Elab.Quick
open MojoGrimoire.Core MojoGrimoire.Check

variable {ctx : Ctx} {e a b : Expr}

def simple (ctx : Ctx) (idx : OwnedIndex) (es : List Expr) (ms : List Bool) :=
  inputs ctx idx false [] [] [] es ms

theorem simple_eq (own : Owner ctx) (es : List Expr) (ms : List Bool) :
    (simple ctx own.idx es ms).value = directArgs ctx es ms := by
  induction es generalizing ms with
  | nil => rfl
  | cons e es ih =>
    rw [single_eq own.correct]
    exact congrArg ((single ctx own.idx e (ms.headD false)).value ++ ·) (ih ms.tail)

/-- A direct variable operand needs only the first binding of its name.
Retain the original sequence comparison and pointer rules. -/
def byValue (own : Owner ctx) (op : BinOp) (e : Expr) : Bool :=
  let ty := match e with
    | .place (.var x) => own.lookup x
    | _ => (refSlots ctx.prog ctx.sl ctx.env e).2
  (ty.bind (seqCompare op)).isNone

theorem byValue_eq (own : Owner ctx) (op : BinOp) (e : Expr) :
    byValue own op e = ((refSlots ctx.prog ctx.sl ctx.env e).2.bind (seqCompare op)).isNone := by
  unfold byValue
  split
  · rw [own.lookup_eq, refSlots, placeTyOf]
  · rfl

def pair (own : Owner ctx) (op : BinOp) (a b : Expr) :=
  let es := [a, b]
  let ms := [byValue own op a, byValue own op b]
  simple ctx own.idx (es.filter (!looksOnly ctx ·))
    ((es.zip ms).filterMap fun (e, m) => if looksOnly ctx e then none else some m)

theorem pair_eq (own : Owner ctx) (op : BinOp) (a b : Expr) :
    (pair own op a b).value = comparedArgs ctx [a, b]
      [((refSlots ctx.prog ctx.sl ctx.env a).2.bind (seqCompare op)).isNone,
       ((refSlots ctx.prog ctx.sl ctx.env b).2.bind (seqCompare op)).isNone] := by
  simp only [pair, simple_eq own, byValue_eq, comparedArgs]

theorem Deaths.pre_eq (d : Deaths) : d.pre = d.result.1 := rfl
theorem Deaths.post_eq (d : Deaths) : d.post = d.result.2.1 := rfl
theorem Deaths.live_eq (d : Deaths) : d.live.list = d.result.2.2 := rfl

theorem Plan.uncovered (p : Plan ctx e) (live : Live) :
    (p.run false live false).result = elabExpr ctx false e live.list :=
  p.eq false live false (by simp)

def Plan.temp (x : Name) (p : Plan ctx e) : Plan ctx (.temp x e) :=
  { run := fun _ after _ =>
      let r := p.run false after false
      ⟨.temp x r.out, .combine (.one (ctx.sl.named (.var x))) r.uses, r.dropped, r.moved, r.work + 1⟩
    eq := by
      intros
      rw [Packed.result]
      simp only [Groups.combine_list, Groups.list, Packed.out_eq, Packed.uses_eq, Packed.dropped_eq, Packed.moved_eq,
        p.uncovered, elabExpr] }

def Plan.unary (own : Owner ctx) (op : UnOp) (p : Plan ctx e) : Plan ctx (.unary op e) :=
  { run := fun top after _ =>
      let ds := simple ctx own.idx [e] [true]
      let d := deaths own.idx ds.value after
      let r := p.run false d.live false
      finish ctx top (.unary op e) (.unary op r.out) r.uses d.pre d.post r.dropped r.moved
        (ds.work + d.work + r.work)
    eq := by
      intros
      simp only [finish_result, Packed.out_eq, Packed.uses_eq, Packed.dropped_eq, Packed.moved_eq,
        p.uncovered, Deaths.pre_eq, Deaths.post_eq, Deaths.live_eq, deaths_result own.correct,
        simple_eq own, elabExpr] }

def Plan.binary (own : Owner ctx) (op : BinOp) (pa : Plan ctx a) (pb : Plan ctx b) :
    Plan ctx (.binary op a b) :=
  { run := fun top after _ =>
      if shortCircuit op a || (op == .and || op == .or) ||
          lateValue ctx.prog a || lateValue ctx.prog b || wrapLiteral a || wrapLiteral b then
        pack (elabExpr ctx top (.binary op a b) after.list) (after.idx.size + 1)
      else
        let ds := pair own op a b
        let d := deaths own.idx ds.value after
        let held := union (if isGetter ctx.prog a then placeUses ctx [a] else [])
          (literalReads ctx a)
        let rbLive := d.live.add held
        let rb := pb.run false rbLive.share false
        let later := rb.uses.collect
        let raLive := d.live.add later.value
        let ra := pa.run false raLive.share false
        finish ctx top (.binary op a b) (.binary op ra.out rb.out) (.combine ra.uses (.one later.value))
          d.pre d.post (ra.dropped.join rb.dropped) (union ra.moved rb.moved)
          (2 + ds.work + d.work + rbLive.work + rb.work + later.work + raLive.work + ra.work)
    eq := by
      intros
      split
      · exact pack_result _ _
      · next no =>
        simp only [Bool.not_eq_true, Bool.or_eq_false_iff] at no
        obtain ⟨⟨⟨⟨⟨short, both⟩, la⟩, lb⟩, wa⟩, wb⟩ := no
        simp only [finish_result, Groups.combine_list, Groups.list, Sequence.join_list, Packed.out_eq, Packed.uses_eq,
          Packed.dropped_eq, Packed.moved_eq, pa.uncovered, pb.uncovered, Live.share_list,
          Live.add_list, Groups.collect_value, Deaths.pre_eq, Deaths.post_eq, Deaths.live_eq,
          deaths_result own.correct, pair_eq own, elabExpr, short, both.1, both.2, la, lb, wa, wb,
          Bool.false_or, Bool.false_eq_true, ↓reduceIte] }

def Plan.leaf (ctx : Ctx) (e : Expr) : Plan ctx e :=
  { run := fun top after _ =>
      match e with
      | .place (.var _) | .int _ | .num _ | .bool _ | .str _ | .funRef _ =>
        pack (elabExpr ctx top e []) 1
      | _ => pack (elabExpr ctx top e after.list) (after.idx.size + 1)
    eq := by
      intros
      split <;> rw [pack_result] <;> first | rfl | simp only [elabExpr, elabPlaceSum] }

mutual
def plan (own : Owner ctx) : (e : Expr) → Plan ctx e
  | .call f args => Args.call own f (plans own args)
  | .binary op a b => .binary own op (plan own a) (plan own b)
  | .unary op e => .unary own op (plan own e)
  | .temp x e => .temp x (plan own e)
  | e => .leaf ctx e

def plans (own : Owner ctx) : (es : List Expr) → Args ctx es
  | [] => .nil ctx
  | e :: es => .cons own (plan own e) (plans own es)
end

/-- Entry for a statement pass which already has both indexes. The
count includes flattening the two ordered results. -/
def indexed (own : Owner ctx) (top : Bool) (e : Expr) (after : Live) : Counted (Elaborated Expr) :=
  let r := (plan own e).run top after false
  let used := r.uses.read
  let dropped := r.dropped.list
  ⟨⟨r.out, used.value, dropped, r.moved⟩, r.work + used.work + dropped.length⟩

theorem indexed_value (own : Owner ctx) (top : Bool) (e : Expr) (after : Live) :
    (indexed own top e after).value = elabExpr ctx top e after.list := by
  simp only [indexed, Groups.read_value]
  exact (plan own e).eq top after false (by simp)

/-- Standalone entry. Build the indexes once for the whole expression. -/
def evaluate (ctx : Ctx) (top : Bool) (e : Expr) (after : List Place) : Counted (Elaborated Expr) :=
  let owned := OwnedIndex.build ctx.owned
  let live := Live.start after
  let r := indexed (.ofIndex ctx owned.value (OwnedIndex.build_correct _)) top e live
  ⟨r.value, owned.work + ctx.env.length + live.work + r.work⟩

theorem evaluate_value (ctx : Ctx) (top : Bool) (e : Expr) (after : List Place) :
    (evaluate ctx top e after).value = elabExpr ctx top e after := by
  simp only [evaluate, indexed_value, Live.start_list]

/-- Starting the two indexes pays off when a nested operation can
share them. In particular a single read of the first live variable
retains the constant-cost path. -/
def operation : Expr → Bool
  | .call .. | .binary .. | .unary .. | .temp .. => true
  | _ => false

def nested : Expr → Bool
  | .call _ (e :: _) | .binary _ e _ | .unary _ e | .temp _ e => operation e
  | _ => false

def prepared (ctx : Ctx) (top : Bool) (e : Expr) (after : List Place) : Elaborated Expr :=
  if nested e then (evaluate ctx top e after).value else elabPrepared ctx top e after

@[csimp] theorem elabExpr_eq_indexed : elabExpr = prepared := by
  funext ctx top e after
  simp only [prepared, evaluate_value, ← elabExpr_eq_prepared, ite_self]

end MojoGrimoire.Elab.Quick
