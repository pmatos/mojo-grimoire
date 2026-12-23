import MojoGrimoire.Elab.MustMembers
import MojoGrimoire.Elab.MustWrite

/-!
Straight-line blocks (#1004). Only a defined proper part can ask whether
the remaining statements replace it. Pass those answers to the statement,
while keeping all suffix writes open across changes of reference bindings.
The exact ordered list of writes for the whole block is available on
demand but no statement inside the block asks for it.
-/

namespace MojoGrimoire.Elab.Flat

open MojoGrimoire.Core MojoGrimoire.Check

local instance : LawfulBEq Place :=
  { eq_of_beq := (Place.beq_iff _ _).mp, rfl := (Place.beq_iff _ _).mpr rfl }

/-- A statement without a child block. A child would inherit writes to
parts beyond those defined by the statement itself. -/
def simple : Stmt → Bool
  | .ifElse .. | .whileLoop .. => false
  | _ => true

/-- An initialized variable defines its parts. An assignment can reuse
the writes already found for its summary, unless it is through a reference. -/
def candidates (sl : Slots) (s : Stmt) (own : List Place) : Counted (List Place) :=
  match s with
  | .decl x _ (some _) => Counted.filter (fun q => ⟨(splitPlace q).1 == x, 0⟩) sl.parts
  | .assign p _ =>
    let bound := Counted.bound sl.aliases (splitPlace p).1
    ⟨if bound.value then [] else own, bound.work⟩
  | _ => ⟨[], 0⟩

theorem candidates_cover (sl : Slots) (s : Stmt) (q : Place)
    (hq : q ∈ defs sl s) (part : (splitPlace q).2.isEmpty = false) :
    q ∈ (candidates sl s (OpenMust.stmt sl s).value).value := by
  cases s with
  | decl x t e =>
    cases e <;> simp only [defs, List.not_mem_nil, List.mem_cons] at hq
    rcases hq with rfl | h
    · contradiction
    · simpa only [candidates, Counted.filter_value, Slots.partsUnder] using h
  | assign p e =>
    simp only [defs, OpenMust.slot_value] at hq
    cases hb : (sl.aliases.lookup (splitPlace p).1).isSome <;>
      cases hs : (OpenMust.slot sl p).value <;> simp [hb, hs] at hq
    simpa only [candidates, Counted.bound_value, hb, OpenMust.stmt, OpenMust.assignment, hs,
      Counted.filter_value, Slots.defines, Bool.false_eq_true, ↓reduceIte] using hq
  | _ => simp [defs] at hq

/-- The suffix writes the statement can observe. The count includes
the candidate search and each query. Charge both length scans and allow
one full scan of the result for each candidate in the statement's
retention test, even when a match is found early. -/
def writes (sl : Slots) (inherited : List Place) (sum : OpenMust) (xs : Counted (List Place)) :
    Counted (List Place) :=
  let hits := Counted.filter (fun q =>
    if (splitPlace q).2.isEmpty then ⟨false, 0⟩ else sum.query sl inherited q) xs.value
  let n := xs.value.length
  let m := hits.value.length
  ⟨hits.value, xs.work + hits.work + n + m + n * m⟩

/-- The suffix is read in its own scope, even when the statement that
defines the candidates changes the bindings. -/
theorem retained_eq (sl next : Slots) (s : Stmt) (rest : List Stmt) (inherited after : List Place) :
    retained sl (writes next inherited (OpenMust.block next rest).value
      (candidates sl s (OpenMust.stmt sl s).value)).value after s =
      retained sl (mustWriteBlock next rest inherited) after s := by
  unfold retained
  refine List.filter_congr fun q hq => ?_
  cases h : (splitPlace q).2.isEmpty
  · have mem := candidates_cover sl s q hq h
    have ne : (splitPlace q).2 ≠ [] := by simpa using h
    simp [writes, Counted.filter_value, ne, mem, OpenMust.query_mem]
  · simp

/-- Live slots, explicit statements, the open summary and the cost of
reading suffixes. The summary carries its own construction cost. -/
structure Result where
  live : List Place
  out : List Stmt
  sum : Counted OpenMust
  reads : Nat

/-- Each suffix supplies its summary to the statement immediately
before it. No step walks the suffix to rebuild that summary. -/
def run (stmt : Ctx → Stmt → LiveTree → List Place → List Place × List Stmt)
    (bare : Stmt → Bool) (ctx : Ctx) (b : List Stmt) (ts : List LiveTree)
    (after : List Place) : Result :=
  match b with
  | [] => ⟨after, [], ⟨⟨[], true⟩, 0⟩, 0⟩
  | s :: rest =>
    let (sl, env) := scopeAfter ctx.prog ctx.sl ctx.env s
    let tail := run stmt bare { ctx with sl, env, owned := ctx.ownedAfter s } rest ts.tail after
    let own := OpenMust.stmt ctx.sl s
    let known := writes sl ctx.mustWrite tail.sum.value (candidates ctx.sl s own.value)
    let here := stmt { ctx with mustWrite := known.value } s (ts.headD (.step .next LiveSum.id)) tail.live
    ⟨here.1, (if bare s then [s] else here.2) ++ tail.out,
      OpenMust.step s own tail.sum, known.work + tail.reads⟩

theorem run_sum (stmt bare ctx b ts after) :
    (run stmt bare ctx b ts after).sum = OpenMust.block ctx.sl b := by
  induction b generalizing ctx ts with
  | nil => rfl
  | cons s rest ih =>
    simp only [run, ih]
    exact OpenMust.step_scope ctx.prog ctx.sl ctx.env s rest

end MojoGrimoire.Elab.Flat
