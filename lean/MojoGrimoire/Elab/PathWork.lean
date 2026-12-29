import MojoGrimoire.Elab.MustMembers

/-!
Count the extra path searches that a demanded loop or case summary makes
(#971). Their continuations distinguish a path that assigns nothing from
one that never leaves. As for an ordinary branch, a join keeps the exact
order and repetitions of the first arm. Charge one operation per hash
table insertion or lookup, independently of collisions, and one per list
cell inspected, including the length used for the count.
-/

namespace MojoGrimoire.Elab.PathWork

open MojoGrimoire.Core MojoGrimoire.Check

local instance : LawfulBEq Place :=
  { eq_of_beq := (Place.beq_iff _ _).mp, rfl := (Place.beq_iff _ _).mpr rfl }

-- Places with the same root and fields still have to compare equal.
local instance : Hashable Place := ⟨fun p => hash (splitPlace p)⟩

/-- Inspect the second arm just through the first match. Index the
visited prefix for later questions about this same arm. -/
def seek (p : Place) (seen : Std.HashSet Place) :
    List Place → Counted (Bool × Std.HashSet Place × List Place)
  | [] => ⟨(false, seen, []), 0⟩
  | y :: ys =>
    let next := seen.insert y
    if p == y then ⟨(true, next, ys), 3⟩ else
      let rest := seek p next ys
      ⟨rest.value, rest.work + 3⟩

theorem seek_value (p : Place) (seen : Std.HashSet Place) (ys : List Place) :
    (seek p seen ys).value.1 = ys.contains p ∧
    ∀ q, ((seek p seen ys).value.2.1.contains q || (seek p seen ys).value.2.2.contains q) =
      (seen.contains q || ys.contains q) := by
  induction ys generalizing seen with
  | nil => exact ⟨rfl, fun _ => rfl⟩
  | cons y ys ih =>
    simp only [seek, List.contains_cons]
    split
    · next h =>
      refine ⟨by simp [h], fun q => ?_⟩
      simp only [Std.HashSet.contains_insert, Bool.beq_comm (a := y) (b := q)]
      grind
    · next h =>
      refine ⟨by simp [h, (ih (seen.insert y)).1], fun q => ?_⟩
      rw [(ih (seen.insert y)).2, Std.HashSet.contains_insert, Bool.beq_comm (a := y) (b := q)]
      grind

/-- Each lookup starts with the shared prefix. A miss extends it, so
even repeated failures inspect the rest of the second arm only once. -/
def intersect (seen : Std.HashSet Place) (ys : List Place) : List Place → Counted (List Place)
  | [] => ⟨[], 0⟩
  | x :: xs =>
    let hit := if seen.contains x then Counted.mk (true, seen, ys) 0 else seek x seen ys
    let rest := intersect hit.value.2.1 hit.value.2.2 xs
    ⟨if hit.value.1 then x :: rest.value else rest.value, 2 + hit.work + rest.work⟩

theorem intersect_value (seen : Std.HashSet Place) (ys xs : List Place) :
    (intersect seen ys xs).value = xs.filter (fun x => seen.contains x || ys.contains x) := by
  induction xs generalizing seen ys with
  | nil => rfl
  | cons x xs ih =>
    cases h : seen.contains x
    · simp only [intersect, h, Bool.false_eq_true, ↓reduceIte, ih, (seek_value x seen ys).1,
        (seek_value x seen ys).2, List.filter_cons, Bool.false_or]
    · simp only [intersect, h, ↓reduceIte, ih, List.filter_cons, Bool.true_or]

/-- Writes common to both arms, in first-arm order. -/
def common (xs ys : List Place) : Counted (List Place) :=
  if ys.isEmpty then ⟨[], 0⟩ else intersect ∅ ys xs

theorem common_value (xs ys : List Place) :
    (common xs ys).value = xs.filter ys.contains := by
  cases ys with
  | nil => simp [common]
  | cons y ys =>
    simp only [common, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, intersect_value,
      Std.HashSet.contains_empty, Bool.false_or]

/-- A compound statement contributes only membership to the surrounding
summary. Count the traversal, insertions, length and distinct entries. -/
def compact (xs : List Place) : Counted (List Place) :=
  if xs.tail.isEmpty then ⟨xs, 0⟩ else
    let index := Std.HashSet.ofList xs
    ⟨index.toList, 3 * xs.length + index.size⟩

theorem compact_mem (xs : List Place) (q : Place) :
    (compact xs).value.contains q = xs.contains q := by
  unfold compact
  split
  · rfl
  · simp only [Std.HashSet.contains_toList, Std.HashSet.contains_ofList]

/-- The first distinct proper part needs no table. From the second on,
keep all of them in one set, using exact equality even for equal paths. -/
inductive Parts where
  | empty
  | one (p : Place)
  | many (entries : Std.HashSet Place)

/-- Count one comparison or one table lookup in a nonempty index. -/
def Parts.find (q : Place) : Parts → Counted Bool
  | .empty => ⟨false, 0⟩
  | .one p => ⟨q == p, 1⟩
  | .many entries => ⟨entries.contains q, 1⟩

/-- On promotion count both insertions, including the first field. -/
def Parts.put (p : Place) : Parts → Counted Parts
  | .empty => ⟨.one p, 0⟩
  | .one r => ⟨.many (((∅ : Std.HashSet Place).insert r).insert p), 2⟩
  | .many entries => ⟨.many (entries.insert p), 1⟩

theorem Parts.find_put (ps : Parts) (p q : Place) :
    ((ps.put p).value.find q).value = (q == p || (ps.find q).value) := by
  cases ps <;> simp only [put, find, Std.HashSet.contains_insert, Std.HashSet.contains_empty,
    Bool.or_false, Bool.beq_comm (b := q)]

/-- Branches need every written slot. Queries need just proper parts,
and no duplicate of a write already guaranteed beyond the block. -/
structure Summary where
  writes : List Place
  parts : Parts
  falls : Bool

/-- The two views of a suffix agree with the ordinary open summary.
A return cuts off the inherited writes, so none may be omitted then. -/
def Represents (outer : Place → Counted Bool) (sum : Summary) (raw : OpenMust) (q : Place) : Prop :=
  sum.writes.contains q = raw.writes.contains q ∧ sum.falls = raw.falls ∧
  ((splitPlace q).2.isEmpty = false →
    (sum.parts.find q).value = (raw.writes.contains q && !(raw.falls && (outer q).value)))

/-- Extend both views in one traversal of the new writes. Only proper
parts need membership tests. Never scan the whole suffix for a variable. -/
def extend (outer : Place → Counted Bool) (tail : Summary) : List Place → Counted Summary
  | [] => ⟨tail, 0⟩
  | p :: ps =>
    let rest := extend outer tail ps
    let parts := rest.value.parts
    let skip := if (splitPlace p).2.isEmpty then Counted.mk true 0 else
      let hit := parts.find p
      if hit.value || !rest.value.falls then hit else
        let past := outer p
        ⟨past.value, hit.work + past.work⟩
    let kept := if skip.value then Counted.mk parts 0 else parts.put p
    ⟨⟨p :: rest.value.writes, kept.value, rest.value.falls⟩,
      rest.work + 1 + skip.work + kept.work⟩

theorem extend_mem {outer : Place → Counted Bool} {tail : Summary} {raw : OpenMust} {q : Place}
    (h : Represents outer tail raw q) (xs : List Place) :
    Represents outer (extend outer tail xs).value ⟨xs ++ raw.writes, raw.falls⟩ q := by
  induction xs with
  | nil => exact h
  | cons p ps ih =>
    obtain ⟨writes, falls, parts⟩ := ih
    simp only [Represents, extend, List.cons_append, List.contains_cons, writes, falls, true_and]
    intro proper
    specialize parts proper
    by_cases eq : q = p
    · subst p
      cases hr : (ps ++ raw.writes).contains q <;> cases hf : raw.falls <;> cases ho : (outer q).value <;>
        simp only [proper, Parts.find_put, parts, hr, hf, ho, Bool.false_eq_true,
          Bool.true_and, Bool.false_and, Bool.true_or, Bool.false_or, Bool.not_false, Bool.not_true,
          ↓reduceIte, beq_self_eq_true]
    · have ne : (q == p) = false := by simp [eq]
      repeat' split
      all_goals simp only [Parts.find_put, ne, Bool.false_or, parts]

/-- Add one statement, coalescing repeated writes of a compound statement
before another branch can read them. -/
def step (outer : Place → Counted Bool) (s : Stmt) (simple : Bool) (own : Counted (List Place))
    (tail : Summary) : Counted Summary :=
  match s with
  | .ret _ => ⟨⟨[], .empty, false⟩, own.work⟩
  | _ =>
    let xs := if simple then Counted.mk own.value 0 else compact own.value
    let next := extend outer tail xs.value
    ⟨next.value, own.work + xs.work + next.work⟩

theorem step_mem (s : Stmt) (simple : Bool) {outer : Place → Counted Bool} {q : Place}
    {own own' : Counted (List Place)} {tail : Summary} {tail' : Counted OpenMust}
    (h : own.value.contains q = own'.value.contains q) (ht : Represents outer tail tail'.value q) :
    Represents outer (step outer s simple own tail).value (OpenMust.step s own' tail').value q := by
  let xs := if simple then Counted.mk own.value 0 else compact own.value
  have hx : xs.value.contains q = own'.value.contains q := by
    unfold xs
    split
    · exact h
    · exact (compact_mem _ _).trans h
  have he := extend_mem ht xs.value
  simp only [Represents, List.contains_append, hx] at he
  cases s <;> simp only [step, OpenMust.step, Counted.prepend_value, Represents, List.contains_append]
  all_goals first | exact he | simp [Parts.find]

/-- Add writes only along a path out. When nothing follows, reuse the
first list, however many loops enclose it. -/
def add (own : Unit → Counted (List Place)) : Option (List Place) → Counted (Option (List Place))
  | none => ⟨none, 0⟩
  | some [] =>
    let first := own ()
    ⟨some first.value, first.work⟩
  | some (p :: ps) =>
    let first := own ()
    let rest := Counted.outside first.value (p :: ps)
    let joined := Counted.prepend rest.value first.value
    ⟨some joined.value, first.work + rest.work + joined.work⟩

theorem add_value (own : Unit → Counted (List Place)) (after : Option (List Place)) :
    (add own after).value = after.map (union (own ()).value) := by
  match after with
  | none => rfl
  | some [] => simp [add, union]
  | some (_ :: _) => simp only [add, Counted.outside_value, Counted.prepend_value, Option.map, union]

/-- A way that never leaves imposes no requirement on the other way. -/
def both : Option (List Place) → Option (List Place) → Counted (Option (List Place))
  | none, b => ⟨b, 0⟩
  | a, none => ⟨a, 0⟩
  | some a, some b =>
    let kept := common a b
    ⟨some kept.value, kept.work⟩

theorem both_value (a b : Option (List Place)) : (both a b).value = bothWays a b := by
  cases a <;> cases b <;> simp only [both, bothWays, common_value]

mutual
/-- Count a path search with separate destinations for restarting the
loop, failing a case and falling through. -/
def visit (assign : Place → Counted (List Place)) : Stmt → (around failed after : Option (List Place)) → Counted (Option (List Place))
  | .assign p _, _, _, after => add (fun _ => assign p) after
  | .ifElse c a b, around, failed, after =>
    if c == .call "$try" [] || c == .bool true then walk assign a around failed after else
    let no := walk assign b around failed after
    if c == .call "$finally" [] || c == .call "$success" [] || c == .call "$leaving" [] then
      let yes := walk assign a around failed no.value
      ⟨yes.value, yes.work + no.work⟩
    else if c == casesHead then
      let yes := walk assign a around no.value after
      ⟨yes.value, yes.work + no.work⟩
    else
      let yes := walk assign a around failed after
      let joined := both yes.value no.value
      ⟨joined.value, yes.work + no.work + joined.work⟩
  | .whileLoop c a, _, _, after =>
    if c == .bool true then
      add (fun _ =>
        let body := walk assign a none (some []) none
        ⟨body.value.getD [], body.work⟩) after
    else ⟨after, 0⟩
  | .ret _, _, _, _ => ⟨some [], 0⟩
  | .loopExit k, around, failed, _ => match k with
    | .breakLoop => ⟨some [], 0⟩
    | .continueLoop => ⟨around, 0⟩
    | .nextCase => ⟨failed, 0⟩
  | _, _, _, after => ⟨after, 0⟩

/-- Each visited statement costs one in addition to its searches. -/
def walk (assign : Place → Counted (List Place)) : List Stmt → (around failed after : Option (List Place)) → Counted (Option (List Place))
  | [], _, _, after => ⟨after, 0⟩
  | s :: rest, around, failed, after =>
    let tail := walk assign rest around failed after
    let here := visit assign s around failed tail.value
    ⟨here.value, 1 + here.work + tail.work⟩
end

mutual
theorem visit_value (assign : Place → Counted (List Place)) (s : Stmt) (r f l : Option (List Place)) :
    (visit assign s r f l).value = pathWrites (fun p => (assign p).value) s r f l := by
  match s with
  | .assign .. => simp only [visit, pathWrites, add_value]
  | .ifElse _ a b =>
    simp only [visit, pathWrites]
    split
    · exact walk_value assign a _ _ _
    · split
      · simp only [walk_value assign a, walk_value assign b]
      · split
        · simp only [walk_value assign a, walk_value assign b]
        · simp only [both_value, walk_value assign a, walk_value assign b]
  | .whileLoop _ a =>
    simp only [visit, pathWrites]
    split
    · simp only [add_value, walk_value assign a]
    · rfl
  | .loopExit k => cases k <;> rfl
  | .ret _ | .pass | .decl .. | .refDecl .. | .expr _ | .discard _ | .print _
  | .drop _ | .dropIfPresent _ => rfl
termination_by structural s

theorem walk_value (assign : Place → Counted (List Place)) (b : List Stmt) (r f l : Option (List Place)) :
    (walk assign b r f l).value = pathWritesBlock (fun p => (assign p).value) b r f l := by
  match b with
  | [] => rfl
  | s :: rest => simp only [walk, pathWritesBlock, visit_value assign s, walk_value assign rest]
termination_by structural b
end

/-- The standalone questions use the ordinary assignment rule. A
traversal can instead supply its shared selection to both walks. -/
def stmt (sl : Slots) := visit (OpenMust.assignment sl)

def block (sl : Slots) := walk (OpenMust.assignment sl)

theorem stmt_value (sl : Slots) (s : Stmt) (r f l : Option (List Place)) :
    (stmt sl s r f l).value = pathWrites (fun p => (OpenMust.assignment sl p).value) s r f l :=
  visit_value _ s r f l

theorem block_value (sl : Slots) (b : List Stmt) (r f l : Option (List Place)) :
    (block sl b r f l).value = pathWritesBlock (fun p => (OpenMust.assignment sl p).value) b r f l :=
  walk_value _ b r f l

end MojoGrimoire.Elab.PathWork
