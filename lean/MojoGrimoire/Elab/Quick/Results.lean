import MojoGrimoire.Elab.Quick.Inputs
import MojoGrimoire.Elab.Quick.Lists

/-!
While an expression is being built, keep uses in their original groups
and concatenate the releases without recopying any operand. Force a
returned reference's origins at a load that needs the order of copies.
-/

namespace MojoGrimoire.Elab.Quick
open MojoGrimoire.Core MojoGrimoire.Check

structure Packed (α : Type) where
  out : α
  uses : Groups
  dropped : Sequence
  moved : List Place
  work : Nat

def Packed.result {α : Type} (r : Packed α) : Elaborated α :=
  ⟨r.out, r.uses.list, r.dropped.list, r.moved⟩

def pack {α : Type} (r : Elaborated α) (work : Nat) : Packed α :=
  ⟨r.out, .one r.uses, .ofList r.dropped, r.transferred, work⟩

theorem pack_result {α : Type} (r : Elaborated α) (work : Nat) :
    (pack r work).result = r := by
  simp only [pack, Packed.result, Groups.list, Sequence.ofList_list]

private def keepLocal (ctx : Ctx) (q : Place) (hit : Counted Bool) : Counted Bool :=
  if hit.value || !ctx.indexOwned then hit else
  let owned := Counted.contains ctx.owned q
  ⟨owned.value, hit.work + owned.work⟩

private theorem keepLocal_value (ctx : Ctx) (q : Place) (hit : Counted Bool) :
    (keepLocal ctx q hit).value = (hit.value || (ctx.indexOwned && ctx.owned.contains q)) := by
  cases h : hit.value <;> cases k : ctx.indexOwned <;> simp [keepLocal, h, k, Counted.contains_value]

/-- Test the locals that may die at the top of an expression against
one traversal of its hidden variables. A single query needs no index. -/
def temporaryDrops (ctx : Ctx) (e : Expr) (locals : List Place) : Counted (List Place) :=
  if locals.isEmpty then ⟨[], 0⟩ else
  let walk := temps e
  let hidden := walk.value.list
  let search : Counted (Place → Counted Bool) :=
    if locals.tail.isEmpty then ⟨Counted.contains hidden, 0⟩ else
    let idx := OwnedIndex.build hidden
    ⟨idx.value.contains, idx.work⟩
  let keep := Counted.filter (fun q => keepLocal ctx q (search.value q)) locals
  ⟨keep.value, walk.work + hidden.length + search.work + keep.work⟩

theorem temporaryDrops_value (ctx : Ctx) (e : Expr) (locals : List Place) :
    (temporaryDrops ctx e locals).value = locals.filter fun q =>
      (tempsIn e).contains q || (ctx.indexOwned && ctx.owned.contains q) := by
  cases locals with
  | nil => rfl
  | cons p rest =>
    cases rest <;>
      simp only [temporaryDrops, List.isEmpty_cons, List.tail_cons, List.isEmpty_nil,
        Bool.false_eq_true, ↓reduceIte, Counted.filter_value, keepLocal_value,
        Counted.contains_value, (OwnedIndex.build_correct (tempsIn e)).contains, temps_list]

/-- Apply the ordinary operation's release order, collecting hidden
variables only at a top-level use that needs them. -/
def operationDrops (ctx : Ctx) (top : Bool) (src e : Expr) (pre post moved : List Place) :
    Counted (Elaborated Expr) :=
  let remaining := diff post moved
  let given := givenLast ctx.prog ctx.sl ctx.env src remaining
  let rest := diff remaining given
  let parts := splitPost ctx (if top then diff rest (locSlots ctx.prog ctx.sl ctx.env src) else rest)
  let last := if top && (ctx.copiedLast || !returnsRef ctx.prog ctx.env src) then
      temporaryDrops ctx e parts.2 else ⟨parts.2, 0⟩
  ⟨.op e [] (diff pre moved ++ given) parts.1 last.value [] moved, last.work⟩

theorem operationDrops_value (ctx : Ctx) (top : Bool) (src e : Expr) (pre post moved : List Place) :
    (operationDrops ctx top src e pre post moved).value =
      Elaborated.opAt ctx top src e [] pre post [] moved := by
  by_cases h : (top && (ctx.copiedLast || !returnsRef ctx.prog ctx.env src)) = true <;>
    simp only [operationDrops, Elaborated.opAt, endDrops, diff, h, Bool.false_eq_true, ↓reduceIte,
      temporaryDrops_value]

/-- The wrapper of the current operation has no need of the uses or
drops of its operands. When nothing dies afterwards there is no need
even for the origins of the result. -/
def finish (ctx : Ctx) (top : Bool) (src e : Expr) (used : Groups)
    (pre post : List Place) (inner : Sequence) (moved : List Place) (work : Nat) : Packed Expr :=
  let r := if post.isEmpty then ⟨Elaborated.op e [] (diff pre moved) [] [] [] moved, 0⟩
    else operationDrops ctx top src e pre post moved
  ⟨r.value.out, used, (Sequence.ofList r.value.dropped).join inner, moved,
    work + r.work + r.value.dropped.length + 1⟩

theorem finish_result (ctx : Ctx) (top : Bool) (src e : Expr) (used : Groups)
    (pre post : List Place) (inner : Sequence) (moved : List Place) (work : Nat) :
    (finish ctx top src e used pre post inner moved work).result =
      Elaborated.opAt ctx top src e used.list pre post inner.list moved := by
  simp only [finish, Packed.result, Sequence.join_list, Sequence.ofList_list]
  split
  · next h =>
    rw [List.isEmpty_iff.mp h]
    simp [Elaborated.opAt, Elaborated.op, endDrops, givenLast, diff, splitPost]
  · simp [operationDrops_value, Elaborated.opAt, Elaborated.op]

def loads (ctx : Ctx) (e : Expr) : Counted (List (List Place)) :=
  if e matches .call .. then
    if !refGetter ctx.prog e && !isGetter ctx.prog e then
      let ps := (origins ctx e).read
      ⟨[ps.value], ps.work + 1⟩
    else ⟨operandLoads ctx e, 1⟩
  else ⟨operandLoads ctx e, 1⟩

theorem loads_value (ctx : Ctx) (e : Expr) : (loads ctx e).value = operandLoads ctx e := by
  cases e <;> try rfl
  case call f args =>
    simp only [loads, ↓reduceIte]
    split
    · next yes =>
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at yes
      simp [Groups.read_value, origins_list, operandLoads, leaves, loadUses, yes.1, yes.2]
    · rfl

def gather (ctx : Ctx) : List Expr → Counted (List (List Place))
  | [] => ⟨[], 0⟩
  | e :: es =>
    let head := loads ctx e
    let tail := gather ctx es
    let all := Counted.prepend tail.value head.value
    ⟨all.value, head.work + tail.work + all.work + 1⟩

theorem gather_value (ctx : Ctx) (es : List Expr) :
    (gather ctx es).value = es.flatMap (operandLoads ctx) := by
  induction es <;> simp_all [gather, Counted.prepend_value, loads_value]

/-- Release each copy on its last load. Testing each selected occurrence
against indexed earlier releases preserves duplicates in both inputs. -/
def schedule (idx : OwnedIndex) (pre : List Place) :
    List (List Place) → Counted (List Place × List Place)
  | [] => ⟨(pre, []), 0⟩
  | slots :: rest =>
    let tail := schedule idx pre rest
    let earlier := OwnedIndex.build tail.value.1
    let loaded := idx.select slots
    let due := Counted.filter earlier.value.contains loaded.value
    let next := Counted.prepend tail.value.2 due.value
    let seen := Live.start slots
    let unread := seen.outside tail.value.1
    ⟨(unread.value, next.value),
      tail.work + earlier.work + loaded.work + due.work + next.work + seen.work + unread.work + 1⟩

theorem schedule_value {idx : OwnedIndex} {owned : List Place} (h : idx.Correct owned)
    (pre : List Place) (ls : List (List Place)) :
    (schedule idx pre ls).value = ls.foldr
      (fun slots (earlier, later) =>
        (earlier.filter (!slots.contains ·),
          owned.filter (fun q => slots.contains q && earlier.contains q) ++ later)) (pre, []) := by
  induction ls with
  | nil => rfl
  | cons slots rest ih =>
    simp only [schedule, Live.outside_value, Live.start_list, Counted.prepend_value,
      Counted.filter_value, (OwnedIndex.build_correct _).contains, h.select, List.foldr_cons]
    rw [← ih, List.filter_filter]
    simp only [Bool.and_comm, diff]

def copies (ctx : Ctx) (idx : OwnedIndex) (src : Expr) (args : List Expr)
    (pre : List Place) : Counted (List Place) :=
  if pre.length ≤ 1 then ⟨pre, pre.length⟩ else
  let es := (inLoadOrder ctx.prog (copyInputs ctx src).1 id args).filter fun e =>
    !loadsGetter ctx.prog e || refGetter ctx.prog e
  let ls := gather ctx es
  let order := schedule idx pre ls.value
  let out := Counted.prepend order.value.2 order.value.1
  ⟨out.value, pre.length + ls.work + order.work + out.work⟩

theorem copies_value {idx : OwnedIndex} {ctx : Ctx} (h : idx.Correct ctx.owned)
    (src : Expr) (args : List Expr) (pre : List Place) :
    (copies ctx idx src args pre).value = copiesFirst ctx src args pre := by
  simp only [copies, copiesFirst]
  split
  · rfl
  · simp only [Counted.prepend_value, schedule_value h, gather_value]

end MojoGrimoire.Elab.Quick
