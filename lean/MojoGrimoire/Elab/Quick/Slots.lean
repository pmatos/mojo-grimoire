import MojoGrimoire.Elab.OwnedIndex
import MojoGrimoire.Elab.LiveHeld
import MojoGrimoire.Elab.Operations

/-!
Shared live slots for nested expressions (#305, #971). Each operand adds
only new occurrences. The list itself is needed at a boundary with the
ordinary rules, so store its concatenations as functions until then.
-/

namespace MojoGrimoire.Elab.Quick

open MojoGrimoire.Core MojoGrimoire.Check

/-- Concatenation in the order of the original walk. -/
structure Sequence where
  push : List Place → List Place
  law : ∀ tail, push tail = push [] ++ tail
  empty : Bool
  empty_iff : empty = true ↔ push [] = []

def Sequence.list (s : Sequence) := s.push []

def Sequence.ofList (ps : List Place) : Sequence :=
  ⟨(ps ++ ·), by simp, ps.isEmpty, by simp⟩

/-- A field operand can force the same live list at every level. Keep
each composition bounded by the number of occurrences it emits. -/
def Sequence.join (a b : Sequence) : Sequence :=
  if h : a.empty then b else if b.empty then a else
  ⟨fun tail => a.push (b.push tail), fun tail => by
    rw [a.law (b.push tail), a.law (b.push []), b.law tail, List.append_assoc],
    false, by rw [a.law (b.push []), List.append_eq_nil_iff, ← a.empty_iff]; simp [h]⟩

theorem Sequence.ofList_list (ps : List Place) : (ofList ps).list = ps := List.append_nil _

theorem Sequence.join_list (a b : Sequence) : (a.join b).list = a.list ++ b.list := by
  unfold join
  split
  · next h => simp [list, a.empty_iff.mp h]
  · split
    · next h => simp [list, b.empty_iff.mp h]
    · exact a.law (b.push [])

/-- A live list and its exact index. The work belongs to the current
operation. An operand inherits the index without paying for it again. -/
structure Live where
  seq : Sequence
  idx : OwnedIndex
  correct : idx.Correct seq.list
  work : Nat

def Live.list (a : Live) := a.seq.list

def Live.share (a : Live) : Live := { a with work := 0 }

theorem Live.share_list (a : Live) : a.share.list = a.list := rfl

def Live.start (ps : List Place) : Live :=
  let index := OwnedIndex.build ps
  ⟨.ofList ps, index.value, by rw [Sequence.ofList_list]; exact OwnedIndex.build_correct ps,
    index.work⟩

theorem Live.start_list (ps : List Place) : (start ps).list = ps := Sequence.ofList_list ps

def Live.outside (a : Live) (ps : List Place) : Counted (List Place) :=
  Counted.filter (fun p =>
    let hit := a.idx.contains p
    ⟨!hit.value, hit.work⟩) ps

theorem Live.outside_value (a : Live) (ps : List Place) :
    (a.outside ps).value = diff ps a.list := by
  simp only [outside, Counted.filter_value, a.correct.contains, diff, list]

/-- Every occurrence in this group is tested against the same earlier
groups, so repetitions in the first contributing group survive. -/
def Live.add (a : Live) (ps : List Place) : Live :=
  let fresh := a.outside ps
  let next := a.idx.append fresh.value
  ⟨a.seq.join (.ofList fresh.value), next.value, by
    rw [Sequence.join_list, Sequence.ofList_list]; exact a.correct.append _,
    a.work + fresh.work + next.work + 1⟩

theorem Live.add_list (a : Live) (ps : List Place) :
    (a.add ps).list = union a.list ps := by
  simp only [add, list, Sequence.join_list, Sequence.ofList_list, outside_value]; rfl

/-- The order of origins and uses is observed only when a consumer
requests the list. Joining two subexpressions takes one node. -/
inductive Groups where
  | one (ps : List Place)
  | join (a b : Groups)

def Groups.list : Groups → List Place
  | .one ps => ps
  | .join a b => union a.list b.list

/-- Drop empty operands before passing uses up the expression tree. -/
def Groups.combine : Groups → Groups → Groups
  | .one [], b => b
  | a, .one [] => a
  | a, b => .join a b

theorem Groups.combine_list (a b : Groups) :
    (a.combine b).list = union a.list b.list := by
  unfold combine
  split <;> simp [list, union]
  exact (List.filter_eq_self.mpr fun _ _ => rfl).symm

def Groups.insert (live : Live) : Groups → Live
  | .one ps => live.add ps
  | .join a b => b.insert (a.insert live)

theorem Groups.insert_list (g : Groups) (a : Live) :
    (g.insert a).list = union a.list g.list := by
  induction g generalizing a with
  | one => exact Live.add_list _ _
  | join l r ihl ihr => rw [insert, ihr, ihl, union_group_places, list]

def Groups.read (g : Groups) : Counted (List Place) :=
  let result := g.insert (.start [])
  ⟨result.list, result.work + result.idx.size⟩

theorem Groups.read_value (g : Groups) : g.read.value = g.list := by
  simp [read, insert_list, Live.start_list, union]

/-- Later operands have to supply their uses to the preceding operand.
Keep that ordered result as one group for the enclosing operation, so
repeated uses of the same slots do not accumulate on a right spine. -/
def Groups.collect : Groups → Counted (List Place)
  | .one ps => ⟨ps, 0⟩
  | g => g.read

theorem Groups.collect_value (g : Groups) : g.collect.value = g.list := by
  cases g <;> first | rfl | exact read_value _

/-- Preserve the exact load and post-operation lists and share the live
index between child operations. -/
structure Deaths where
  pre : List Place
  post : List Place
  live : Live
  work : Nat

def Deaths.result (d : Deaths) := (d.pre, d.post, d.live.list)

abbrev Inputs := List (List Place × Bool)

def deaths (owned : OwnedIndex) (direct : Inputs) (after : Live) : Deaths :=
  let refs := OperandDeaths.byRef [] direct
  let vals := OperandDeaths.byVal [] direct
  let atLoad := after.share.add refs.value
  let ended := after.outside refs.value
  let loaded := atLoad.outside vals.value
  let mine := Counted.filter owned.contains loaded.value
  let pre := OwnedIndex.outer mine.value
  let last := owned.select ended.value
  let post := OwnedIndex.outer last.value
  let gone := Counted.prepend loaded.value ended.value
  let held := owned.under gone.value
  let live := (atLoad.add vals.value).add held.value
  ⟨pre.value, post.value, live.share,
    refs.work + vals.work + ended.work + loaded.work + mine.work + pre.work +
    last.work + post.work + gone.work + held.work + live.work⟩

local instance : LawfulBEq Place :=
  {eq_of_beq := (Place.beq_iff _ _).mp, rfl := (Place.beq_iff _ _).mpr rfl}

theorem deaths_result {idx : OwnedIndex} {owned : List Place} (h : idx.Correct owned)
    (direct : Inputs) (after : Live) :
    (deaths idx direct after).result = opDrops owned direct after.list := by
  simp only [deaths, Deaths.result, OperandDeaths.byRef_value, OperandDeaths.byVal_value,
    Live.outside_value, Live.share_list, Live.add_list, OwnedIndex.outer_value, Counted.filter_value,
    h.contains, h.select, h.under, Counted.prepend_value, opDrops, OperandDeaths.dying_operands, diff]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · rw [List.filter_filter]
  · apply congrArg outerOnly
    exact List.filter_congr fun p _ => by simp [List.mem_filter]

end MojoGrimoire.Elab.Quick
