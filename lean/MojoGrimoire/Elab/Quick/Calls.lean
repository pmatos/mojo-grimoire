import MojoGrimoire.Elab.Quick.Results

/-!
Run nested calls with a shared owned index. A covered result permits
omitting a reference operand only if its parameter contributes the
operand's origins. A load through a reference does not promise that
unowned origins are live. Delayed evaluation keeps its usual schedule.
-/

namespace MojoGrimoire.Elab.Quick
open MojoGrimoire.Core MojoGrimoire.Check

structure Owner (ctx : Ctx) where
  idx : OwnedIndex
  correct : idx.Correct ctx.owned
  lookup : Name → Option Ty
  lookup_eq : ∀ x, lookup x = ctx.env.lookup x

/-- Build the variable table once. An enclosing pass with its own
lookup proof can supply that lookup directly in `Owner`. -/
def Owner.ofIndex (ctx : Ctx) (idx : OwnedIndex) (h : idx.Correct ctx.owned) : Owner ctx :=
  let names := firstNamed Prod.fst ctx.env
  ⟨idx, h, fun x => names[x]?.map Prod.snd, by
    intro x
    simp only [names, firstNamed_eq]
    generalize ctx.env = vars
    induction vars with
    | nil => rfl
    | cons entry rest ih =>
      obtain ⟨n, t⟩ := entry
      by_cases he : x = n
      · subst x; simp [List.lookup]
      · have hx : (x == n) = false := by simp [he]
        simp [List.lookup, hx, Ne.symm he, ih]⟩

structure Plan (ctx : Ctx) (e : Expr) where
  run : Bool → Live → Bool → Packed Expr
  eq : ∀ top live covered, (covered = true → locSlots ctx.prog ctx.sl ctx.env e ⊆ live.list) →
    (run top live covered).result = elabExpr ctx top e live.list

structure Args (ctx : Ctx) (es : List Expr) where
  run : Live → List Bool → List (Option (List Place)) → Live → List Bool → Packed (List Expr)
  eq : ∀ a ms backs live turns, Holds (directArgs ctx es ms) a.list →
    (run a ms backs live turns).result = elabOps ctx es a.list [] [] .written backs live.list turns

variable {ctx : Ctx} {e : Expr} {es : List Expr}

theorem Packed.out_eq {α} (p : Packed α) : p.out = p.result.out := rfl
theorem Packed.uses_eq {α} (p : Packed α) : p.uses.list = p.result.uses := rfl
theorem Packed.dropped_eq {α} (p : Packed α) : p.dropped.list = p.result.dropped := rfl
theorem Packed.moved_eq {α} (p : Packed α) : p.moved = p.result.transferred := rfl

def Args.nil (ctx : Ctx) : Args ctx [] :=
  ⟨fun _ _ _ _ _ => ⟨[], .one [], .ofList [], [], 1⟩, by intros; rfl⟩

def Args.cons (own : Owner ctx) (p : Plan ctx e) (tail : Args ctx es) : Args ctx (e :: es) :=
  { run := fun a ms backs live turns =>
      if ctx.standing || isGetter ctx.prog e || wrapLiteral e || !(literalReads ctx e).isEmpty then
        pack (elabOps ctx (e :: es) a.list [] [] .written backs live.list turns)
          (a.idx.size + live.idx.size + 1)
      else
        let rs := tail.run a ms.tail backs.tail live turns.tail
        let later := rs.uses.collect
        let next := a.share.add later.value
        let r := p.run false next.share (borrow ctx e (ms.headD false))
        ⟨r.out :: rs.out, .combine (.combine r.uses (.one (ctx.sl.passed e))) (.one later.value),
          r.dropped.join rs.dropped, union r.moved rs.moved, r.work + rs.work + later.work + next.work + 1⟩
    eq := by
      intro a ms backs live turns held
      split
      · exact pack_result _ _
      · next no =>
        simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_true,
          Bool.not_eq_false, List.isEmpty_iff] at no
        obtain ⟨⟨⟨stand, getter⟩, wrap⟩, lit⟩ := no
        rw [single_eq own.correct] at held
        have more : Holds (directArgs ctx es ms.tail) a.list :=
          fun ps hp => held ps (List.mem_append_right _ hp)
        have ht := tail.eq a ms.tail backs.tail live turns.tail more
        let rs := tail.run a ms.tail backs.tail live turns.tail
        have hd := p.eq false (a.share.add rs.uses.collect.value).share (borrow ctx e (ms.headD false)) (by
          intro b
          rw [borrowed own.correct b] at held
          rw [Live.share_list, Live.add_list, Groups.collect_value, Live.share_list]
          exact (held _ List.mem_cons_self).trans (left _ _))
        have empty : union ([] : List Place) [] = [] := rfl
        simp only [rs, Live.share_list, Live.add_list, Groups.collect_value, Packed.uses_eq, ht] at hd
        rw [Packed.result]
        simp only [Groups.combine_list, Groups.list, Groups.collect_value, Sequence.join_list, Packed.out_eq, Packed.uses_eq,
          Packed.dropped_eq, Packed.moved_eq, ht, elabOps, Ctx.inTurn, stand, Bool.false_and,
          Bool.false_or, Ctx.plain_eq ctx stand, getter, wrap, lit, Bool.false_eq_true, ↓reduceIte,
          empty, OperandOrder.past, OperandOrder.live, assigned, OperandOrder.assigns,
          List.headD_nil, List.tail_nil, List.isEmpty_nil, Bool.not_true, ite_self]
        simp only [hd]
        simp [union] }

/-- Pass on a coverage guarantee only when evaluation follows the
ordinary argument order and no release is due before a late load. -/
def Args.apply (p : Args ctx es) (a : Live) (ms : List Bool) (due : List (List Place))
    (order : OperandOrder) (backs : List (Option (List Place))) (live : Live) (turns : List Bool) :
    Packed (List Expr) :=
  match due, order with
  | [], .written => p.run a ms backs live turns
  | _, _ => pack (elabOps ctx es a.list [] due order backs live.list turns)
      (a.idx.size + live.idx.size + 1)

theorem Args.apply_eq (p : Args ctx es) (a : Live) (ms : List Bool) (due : List (List Place))
    (order : OperandOrder) (backs : List (Option (List Place))) (live : Live) (turns : List Bool)
    (held : Holds (directArgs ctx es ms) a.list) :
    (p.apply a ms due order backs live turns).result =
      elabOps ctx es a.list [] due order backs live.list turns := by
  cases due <;> cases order <;> first | exact p.eq _ _ _ _ _ held | exact pack_result _ _

def callInputs (ctx : Ctx) (idx : OwnedIndex) (f : Name) (args : List Expr) (covered : Bool) :=
  let extra := mutHeld ctx args (callParams ctx.prog f)
  let ms := callModes ctx.prog f
  match callSig ctx.prog f with
  | .ok sig => inputs ctx idx covered sig.originNames extra sig.params args ms
  | .error _ => inputs ctx idx false [] extra [] args ms

theorem callInputs_trim (own : Owner ctx) (f : Name) (args : List Expr) (a : Live) (covered : Bool)
    (hc : covered = true → locSlots ctx.prog ctx.sl ctx.env (.call f args) ⊆ a.list)
    (back : List Place) :
    Trim (union a.list back) (callInputs ctx own.idx f args covered).value
      (directArgs ctx args (callModes ctx.prog f) ++ mutHeld ctx args (callParams ctx.prog f)) := by
  unfold callInputs
  cases h : callSig ctx.prog f with
  | error => exact inputs_trim own.correct false _ _ _ _ _ _ (by simp)
  | ok sig =>
    apply inputs_trim own.correct
    intro yes
    have slots := hc yes
    simp only [locSlots, h] at slots
    exact (left _ _).trans (slots.trans (left _ _))

def Args.call (own : Owner ctx) (f : Name) (p : Args ctx es) : Plan ctx (.call f es) :=
  { run := fun top after covered =>
      let backs := backReads ctx es (callParams ctx.prog f)
      let ds := callInputs ctx own.idx f es covered
      let start := after.share.add (backUses backs)
      let d := deaths own.idx ds.value start
      let gone := match callSig ctx.prog f with
        | .ok sig => transferredArgs ctx.sl false sig.params es
        | .error _ => []
      let pre := copies ctx own.idx (.call f es) es (diff d.pre gone)
      let due := copyDrops ctx (.call f es) es pre.value
      let next := d.live.add gone
      let r := p.apply next.share (callModes ctx.prog f) due
        (refFirst ctx (.call f es) es (operandOrder f)) (backLive [] backs) after (calledArgs ctx.prog f es)
      finish ctx (top && !writesBack ctx.prog es (callParams ctx.prog f)) (.call f es) (.call f r.out)
        r.uses (diff pre.value due.flatten) (diff d.post gone) r.dropped (union gone r.moved)
        (ds.work + start.work + d.work + pre.work + next.work + r.work)
    eq := by
      intro top after covered hc
      let backs := backReads ctx es (callParams ctx.prog f)
      let a := after.share.add (backUses backs)
      let ds := callInputs ctx own.idx f es covered
      let d := deaths own.idx ds.value a
      have hd := deaths_result own.correct ds.value a
      simp only [a, Live.add_list, Live.share_list, ds, (callInputs_trim own f es after covered hc _).drops] at hd
      have hpre := congrArg Prod.fst hd
      have hpost := congrArg (fun x => x.2.1) hd
      have hl := congrArg (fun x => x.2.2) hd
      simp only [Deaths.result] at hpre hpost hl
      have held (gone : List Place) :
          Holds (directArgs ctx es (callModes ctx.prog f)) (d.live.add gone).share.list := by
        simp only [Live.share_list, Live.add_list, d, ds, a, hl]
        exact (holds_drops _ _ _ _).weaken (left _ _)
      simp only [d, ds, a, backs] at held hpre hpost hl
      simp only [finish_result, Packed.out_eq, Packed.uses_eq, Packed.dropped_eq, Packed.moved_eq,
        p.apply_eq _ _ _ _ _ _ _ (held _), Live.share_list, Live.add_list, copies_value own.correct,
        hpre, hpost, hl, elabExpr]
      rfl }

end MojoGrimoire.Elab.Quick
