import MojoGrimoire.Elab.Quick.Coverage

/-!
Request the origins of a reference only at its first uncovered use.
In particular, a load through a returned reference selects owned
occurrences, whereas a further borrow keeps the whole group.
-/

namespace MojoGrimoire.Elab.Quick
open MojoGrimoire.Core MojoGrimoire.Check

mutual
def origins (ctx : Ctx) : Expr → Groups
  | .call f args =>
    match callSig ctx.prog f with
    | .ok sig => .join (arguments ctx sig.originNames sig.params args)
        (.one (givenPointed ctx.prog ctx.sl ctx.env sig (.call f args)))
    | .error _ => .one []
  | .binary op a b =>
    if givesView ctx.prog ctx.env (.binary op a b) then .join (origins ctx a) (origins ctx b)
    else .one []
  | e => .one (locSlots ctx.prog ctx.sl ctx.env e)

def arguments (ctx : Ctx) (os : List Name) : List Param → List Expr → Groups
  | prm :: ps, e :: es =>
    let next := arguments ctx os ps es
    if os.contains prm.name then
      .join (match prm.conv, e with
        | .owned, .transfer p => .one (ctx.sl.of p)
        | .owned, _ => if isView prm.ty then origins ctx e else .one []
        | _, _ => origins ctx e) next
    else .join (.one ((openedBy ctx.prog ctx.sl ctx.env os prm e).flatMap fun q => ctx.sl.of q.place)) next
  | _, _ => .one []
end

mutual
theorem origins_list (ctx : Ctx) (e : Expr) :
    (origins ctx e).list = locSlots ctx.prog ctx.sl ctx.env e := by
  cases e <;> try (simp only [origins, Groups.list]; done)
  case call f args =>
    cases h : callSig ctx.prog f <;> simp only [origins, locSlots, h, Groups.list, arguments_list]
  case binary op a b =>
    rw [origins, locSlots]
    split <;> simp only [Groups.list, origins_list]
termination_by structural e

theorem arguments_list (ctx : Ctx) (os : List Name) (ps : List Param) (es : List Expr) :
    (arguments ctx os ps es).list = originArgs ctx.prog ctx.sl ctx.env os ps es := by
  match ps, es with
  | prm :: rest, e :: tail =>
    have he := origins_list ctx e
    have ht := arguments_list ctx os rest tail
    obtain ⟨c, n, t⟩ := prm
    cases c <;> simp only [arguments, originArgs] <;> split
    all_goals first
      | exact congrArg (union _) ht
      | exact congr (congrArg union he) ht
      | cases e <;> cases isView t <;>
          simp only [Groups.list, Bool.false_eq_true, ↓reduceIte, he, ht]
  | [], _ | _ :: _, [] => simp [arguments, originArgs, Groups.list]
termination_by structural es
end

/-- A direct use with its passing mode. -/
def located (ctx : Ctx) (idx : OwnedIndex) (e : Expr) (m : Bool) : Counted (List Place × Bool) :=
  let slots := (origins ctx e).read
  if m then
    let selected := idx.select slots.value
    ⟨(selected.value, m), slots.work + selected.work⟩
  else ⟨(slots.value, m), slots.work⟩

variable {ctx : Ctx} {idx : OwnedIndex}

theorem located_eq (h : idx.Correct ctx.owned) (e : Expr) (m : Bool) :
    (located ctx idx e m).value = locOperand ctx e m := by
  cases m <;> simp [located, h.select, Groups.read_value, origins_list, locOperand]

/-- Bracketed literals and late loads have their own rules. A place
with just one slot can name it even if the body does not own it. -/
def operand (ctx : Ctx) (idx : OwnedIndex) (e : Expr) (m : Bool) : Counted (List Place × Bool) :=
  match e with
  | .place p =>
    let slots := ctx.sl.of p
    if m && slots.length > 1 then
      let result := idx.select slots
      ⟨(result.value, m), result.work + slots.length⟩
    else ⟨(slots, m), slots.length⟩
  | .list .. | .withDrops .. => ⟨directOf ctx e m, ctx.owned.length + 1⟩
  | .call .. => if lateValue ctx.prog e then ⟨directOf ctx e m, 1⟩ else located ctx idx e m
  | _ => located ctx idx e m

theorem operand_eq (h : idx.Correct ctx.owned) (e : Expr) (m : Bool) :
    (operand ctx idx e m).value = directOf ctx e m := by
  cases e <;> simp only [operand] <;> first | rfl | exact located_eq h _ _ | skip
  case place p =>
    rw [directOf]
    split <;> first | rfl | simp only [h.select]
  case call f args =>
    split
    · rfl
    · next no => rw [located_eq h, directOf, ite_eq_right no]

def single (ctx : Ctx) (idx : OwnedIndex) (e : Expr) (m : Bool) : Counted Inputs :=
  match e with
  | .temp _ (.list .int [inner]) =>
    let first := operand ctx idx inner true
    let second := operand ctx idx e m
    ⟨[first.value, second.value], first.work + second.work + 1⟩
  | _ =>
    if lateValue ctx.prog e then ⟨[([], true)], 1⟩ else
    let d := operand ctx idx e m
    ⟨[d.value], d.work + 1⟩

theorem single_eq (h : idx.Correct ctx.owned) (e : Expr) (es : List Expr) (ms : List Bool) :
    directArgs ctx (e :: es) ms =
      (single ctx idx e (ms.headD false)).value ++ directArgs ctx es ms.tail := by
  unfold single
  split
  · simp [directArgs, operand_eq h]
  · rename_i other
    rw [directArgs]
    · split <;> simp [operand_eq h]
    · intro n i bad; subst e; exact other n i rfl

/-- The direct group of a call passed by reference is exactly its
origins, unless read late for a value. -/
def borrow (ctx : Ctx) (e : Expr) (m : Bool) : Bool :=
  (e matches .call ..) && !m && !lateValue ctx.prog e

theorem borrowed (h : idx.Correct ctx.owned) {e : Expr} {m : Bool}
    (b : borrow ctx e m = true) :
    (single ctx idx e m).value = [(locSlots ctx.prog ctx.sl ctx.env e, false)] := by
  cases e <;> simp [borrow] at b
  simp [single, b.1, b.2, operand_eq h, directOf, locOperand]

/-- A named origin parameter, unless its argument may be copied. -/
def named (os : List Name) : List Param → Bool
  | [] => false
  | p :: _ => os.contains p.name && p.conv != .owned

theorem named_subset {os : List Name} {ps : List Param} (hn : named os ps = true)
    (ctx : Ctx) (e : Expr) (es : List Expr) :
    locSlots ctx.prog ctx.sl ctx.env e ⊆ originArgs ctx.prog ctx.sl ctx.env os ps (e :: es) := by
  cases ps with
  | nil => contradiction
  | cons p ps =>
    obtain ⟨c, n, t⟩ := p
    cases c <;> simp [named] at hn <;> simp [originArgs, hn] <;> exact left _ _

theorem tail_subset (ctx : Ctx) (os : List Name) (ps : List Param) (e : Expr) (es : List Expr) :
    originArgs ctx.prog ctx.sl ctx.env os ps.tail es ⊆
      originArgs ctx.prog ctx.sl ctx.env os ps (e :: es) := by
  cases ps with
  | nil => cases es <;> simp [originArgs]
  | cons p ps => simp only [originArgs]; split <;> exact right _ _

/-- Build the direct groups, omitting only reference groups known
live through the enclosing result. Keep the extra mutable reads last. -/
def inputs (ctx : Ctx) (idx : OwnedIndex) (covered : Bool) (os : List Name)
    (extra : Inputs) : List Param → List Expr → List Bool → Counted Inputs
  | _, [], _ => ⟨extra, 0⟩
  | ps, e :: es, ms =>
    let tail := inputs ctx idx covered os extra ps.tail es ms.tail
    if covered && named os ps && borrow ctx e (ms.headD false) then
      ⟨tail.value, tail.work + 1⟩
    else
      let d := single ctx idx e (ms.headD false)
      ⟨d.value ++ tail.value, d.work + tail.work + 1⟩

theorem inputs_trim (h : idx.Correct ctx.owned) (covered : Bool) (os : List Name)
    (extra : Inputs) (ps : List Param) (es : List Expr) (ms : List Bool) (a : List Place)
    (hc : covered = true → originArgs ctx.prog ctx.sl ctx.env os ps es ⊆ a) :
    Trim a (inputs ctx idx covered os extra ps es ms).value (directArgs ctx es ms ++ extra) := by
  induction es generalizing ps ms with
  | nil => exact .same _
  | cons e es ih =>
    have tail := ih ps.tail ms.tail (fun c => (tail_subset ctx os ps e es).trans (hc c))
    rw [single_eq h, List.append_assoc, inputs]
    split
    · next yes =>
      simp only [Bool.and_eq_true] at yes
      obtain ⟨⟨c, n⟩, b⟩ := yes
      rw [borrowed h b]
      exact .skipGroup ((named_subset n ctx e es).trans (hc c)) tail
    · exact tail.prepend _

end MojoGrimoire.Elab.Quick
