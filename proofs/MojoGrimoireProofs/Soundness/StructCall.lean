import MojoGrimoireProofs.Soundness.StructRead
import MojoGrimoireProofs.Soundness.ScalarOrder
import MojoGrimoireProofs.Soundness.ScalarBind

/-!
What a call does with the temporaries it made for its arguments once its
function returns. A construction passed to a `read` parameter of a struct
type is a temporary, in a cell of its own, which the function borrows and
leaves whole. Once the function returns, the call destroys each
temporary, the last made first: each cell then holds its blank, and no
other cell changes. The temporaries are in distinct cells, so each is
still whole when its turn comes.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- The cell of the temporary that the value `x` a call made names among
the arguments `as`, when it is one. -/
def madeLoc (as : List Arg) : Made → Option Nat
  | .arg i => match as[i]? with
    | some (.temp r) => some r.loc
    | _ => none
  | .hidden _ => none

/-- Each of the values `made` that a call made is a temporary among its
arguments `as`, at the root of its cell, which holds a whole value. -/
def TempsWhole (prog : Program) (as : List Arg) (store : Array Value) (made : List Made) : Prop :=
  ∀ x ∈ made, ∃ i r, x = .arg i ∧ as[i]? = some (.temp r) ∧ r.path = [] ∧
    ∃ w t, store[r.loc]? = some w ∧ WholeValue prog t w

/-- Destroying the temporaries `made`, in order, in distinct cells that
each hold a whole value, in a program with no destructor, leaves the
store of the same size, with every other cell as it was. -/
theorem dropTemps {prog : Program} (noDeinit : NoDeinit prog) (n : Nat) (drop : Place → EvalM Unit)
    (as : List Arg) : ∀ (made : List Made) (t : Machine), TempsWhole prog as t.store made →
      (made.filterMap (madeLoc as)).Nodup →
      Executes (made.forM fun
        | .arg i => match as[i]? with
          | some (.temp r) => destroyRef r (destroy prog n)
          | _ => pure ()
        | .hidden p => drop p) t
        (fun _ store => store.size = t.store.size ∧
          ∀ i, i ∉ made.filterMap (madeLoc as) → store[i]? = t.store[i]?)
  | [], t, _, _ => Executes.pure ⟨rfl, fun _ _ => rfl⟩
  | x :: rest, t, whole, distinct => by
    obtain ⟨i, r, rfl, temp, root, w, ty, slot, hw⟩ := whole x (.head _)
    have locHere : madeLoc as (.arg i) = some r.loc := by simp [madeLoc, temp]
    rw [List.filterMap_cons, locHere] at distinct
    obtain ⟨fresh, restDistinct⟩ := List.nodup_cons.mp distinct
    rw [List.forM]
    simp only [temp]
    obtain ⟨loc, path⟩ := r
    simp only at root
    subst root
    refine (destroyTemp noDeinit slot hw n).bind fun _ s ⟨_, _, stored⟩ => ?_
    have valid : loc < t.store.size := (getElem?_eq_some_iff.mp slot).choose
    have restWhole : TempsWhole prog as s.store rest := by
      intro y mem
      obtain ⟨j, r', eq, temp', root', w', ty', slot', hw'⟩ := whole y (.tail _ mem)
      have yLoc : madeLoc as y = some r'.loc := by simp [eq, madeLoc, temp']
      have ne : r'.loc ≠ loc := fun same =>
        fresh (List.mem_filterMap.mpr ⟨y, mem, by rw [yLoc, same]⟩)
      refine ⟨j, r', eq, temp', root', w', ty', ?_, hw'⟩
      rw [stored]
      exact (Array.getElem?_setIfInBounds_ne (Ne.symm ne)).trans slot'
    refine (dropTemps noDeinit n drop as rest s restWhole restDistinct).weaken fun _ store ⟨size, same⟩ => ?_
    refine ⟨by rw [size, stored]; simp, fun j out => ?_⟩
    have notHere : j ≠ loc := fun h => out (by simp [locHere, h])
    have notRest : j ∉ rest.filterMap (madeLoc as) := fun h => out (by
      simp only [List.filterMap_cons, locHere]
      exact List.mem_cons_of_mem _ h)
    rw [same j notRest, stored]
    exact Array.getElem?_setIfInBounds_ne (Ne.symm notHere)

/-- The cell of a temporary among the arguments is one of their
temporaries' cells. -/
theorem temp_mem_tempLocs : ∀ {as : List Arg} {k : Nat} {q : Ref}, as[k]? = some (.temp q) →
    q.loc ∈ tempLocs as
  | [], _, _, hk => by simp at hk
  | b :: bs, 0, q, hk => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
    subst hk
    simp [tempLocs]
  | b :: bs, k + 1, q, hk => by
    have := temp_mem_tempLocs (as := bs) (by simpa using hk)
    rcases b with _ | _ | _ <;> simp [tempLocs, this]

/-- Two temporaries among arguments whose temporaries are in distinct
cells, in the same cell, are the same argument. -/
theorem tempLocs_inj : ∀ {as : List Arg}, (tempLocs as).Nodup → ∀ {i j : Nat} {r r' : Ref},
    as[i]? = some (.temp r) → as[j]? = some (.temp r') → r.loc = r'.loc → i = j
  | [], _, _, _, _, _, hi, _, _ => by simp at hi
  | a :: as, distinct, i, j, r, r', hi, hj, same => by
    have rest : (tempLocs as).Nodup := by
      rcases a with _ | _ | _ | _ <;> simp only [tempLocs] at distinct <;>
        first | exact distinct | exact (List.nodup_cons.mp distinct).2
    have mem : ∀ {k : Nat} {q : Ref}, as[k]? = some (.temp q) → q.loc ∈ tempLocs as :=
      fun hk => temp_mem_tempLocs hk
    cases i <;> cases j
    · rfl
    · rename_i j
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      have inRest := mem (by simpa using hj)
      simp only [tempLocs, List.nodup_cons] at distinct
      exact absurd (same ▸ inRest) distinct.1
    · rename_i i
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
      subst hj
      have inRest := mem (by simpa using hi)
      simp only [tempLocs, List.nodup_cons] at distinct
      exact absurd (same.symm ▸ inRest) distinct.1
    · rename_i i j
      exact congrArg (· + 1) (tempLocs_inj rest (by simpa using hi) (by simpa using hj) same)

/-- An evaluated argument that is no operand waiting to fill a temporary:
the call makes a temporary only for an argument it passes as one. -/
def NoPendingTemp (p : Pending) : Prop := ∀ o n r, p ≠ .temp o r ∧ p ≠ .literal o n r

/-- What a call makes, for evaluated arguments none of which waits to fill
a temporary, is the temporaries among them, each once. -/
theorem madeBy_temps {ps : List Pending} (each : ∀ p ∈ ps, NoPendingTemp p) :
    (∀ x ∈ madeBy 0 ⟨[], []⟩ ps, ∃ j r, x = .arg j ∧ ps[j]? = some (.arg (.temp r))) ∧
      (madeBy 0 ⟨[], []⟩ ps).Nodup := by
  unfold madeBy
  have turns : ∀ js : List Nat, inTurn [] js = js := fun _ => rfl
  have key : ∀ a b : List Made, b = [] → a ++ b = a := by
    rintro a _ rfl
    exact List.append_nil a
  dsimp only
  rw [turns, key _ _ (List.flatMap_eq_nil_iff.mpr fun j _ => ?waiting)]
  case waiting =>
    cases held : ps[j]? with
    | none => simp
    | some p =>
      have plain := each p (List.mem_of_getElem? held)
      cases p with
      | temp o r => exact absurd rfl (plain o none r).1
      | literal o x r => exact absurd rfl (plain o x r).2
      | _ => simp
  simp only [List.length_nil, Nat.zero_max, List.getElem?_nil, Option.getD_none,
    List.map_nil, List.nil_append, Nat.add_zero]
  refine ⟨fun x mem => ?_, ?_⟩
  · obtain ⟨j, -, hx⟩ := List.mem_flatMap.mp mem
    split at hx
    · rename_i r heq
      exact ⟨j, _, by simpa using hx, heq⟩
    · simp at hx
  · refine List.pairwise_flatMap.mpr ⟨fun j _ => ?_, ?_⟩
    · split <;> simp
    · refine (List.nodup_range).imp fun {a b} ne => ?_
      intro x ha y hb
      split at ha <;> split at hb <;> simp_all

/-- Arguments none of which is written back write nothing back. -/
theorem writeBacks_none (destroy : Value → EvalM Unit) : ∀ {as : List Arg}, (∀ a ∈ as, ∀ r b made, a ≠ .tempWith r b made) →
    writeBacks destroy as = pure ()
  | [], _ => rfl
  | a :: as, plain => by
    have rest := writeBacks_none destroy fun b mem => plain b (.tail _ mem)
    unfold writeBacks
    rw [rest]
    cases a with
    | tempWith r b made => exact absurd rfl (plain _ (.head _) r b made)
    | _ => rfl

/-- What a call does once its function returns, for evaluated arguments
`ps`, none of which waits to fill a temporary, read into the arguments
`as`: it destroys its result when it is a statement, which changes
nothing, then each temporary among `as`, which holds a whole value in a
cell of its own. The store keeps its size, and every cell but those of
the temporaries. -/
theorem callEnd_temps {prog : Program} (noDeinit : NoDeinit prog) {n : Nat} {env : Env}
    {discard : Bool} {ps : List Pending} {r : Result} {store : Array Value} {t : Machine}
    (each : ∀ p ∈ ps, NoPendingTemp p)
    (whole : ∀ (j : Nat) (q : Ref), ps[j]? = some (Pending.arg (Arg.temp q)) → q.path = [] ∧
      ∃ w ty, t.store[q.loc]? = some w ∧ WholeValue prog ty w)
    (distinct : (tempLocs (ps.map (pendingValue store))).Nodup)
    (noBack : ∀ a ∈ ps.map (pendingValue store), ∀ r b made, a ≠ .tempWith r b made)
    (result : discard = true → Executes (destroy prog n r.owned) t (fun _ s => s = t.store)) :
    Executes (callEnd prog n env discard ps r (ps.map (pendingValue store))) t
      (fun _ s => s.size = t.store.size ∧
        ∀ i, i ∉ tempLocs (ps.map (pendingValue store)) → s[i]? = t.store[i]?) := by
  obtain ⟨members, nodup⟩ := madeBy_temps each
  generalize has : ps.map (pendingValue store) = as at distinct noBack ⊢
  have argOf {j : Nat} {q : Ref} (h : ps[j]? = some (Pending.arg (Arg.temp q))) : as[j]? = some (.temp q) := by
    simp [← has, h, pendingValue]
  have tempsWhole : TempsWhole prog as t.store (madeBy 0 ⟨[], []⟩ ps).reverse := by
    intro x mem
    obtain ⟨j, q, rfl, hj⟩ := members x (List.mem_reverse.mp mem)
    obtain ⟨root, w, ty, slot, hw⟩ := whole j q hj
    exact ⟨j, q, rfl, argOf hj, root, w, ty, slot, hw⟩
  have madeLoc_some {x : Made} {l : Nat} (h : madeLoc as x = some l) :
      ∃ i q, x = .arg i ∧ as[i]? = some (.temp q) ∧ q.loc = l := by
    match x with
    | .arg i =>
      simp only [madeLoc] at h
      split at h
      · rename_i q hq
        exact ⟨i, q, rfl, hq, Option.some.inj h⟩
      · cases h
    | .hidden _ => simp [madeLoc] at h
  have locsNodup : ((madeBy 0 ⟨[], []⟩ ps).reverse.filterMap (madeLoc as)).Nodup := by
    refine List.Pairwise.filterMap (R := fun a b : Made => a ≠ b) (S := fun a b : Nat => a ≠ b) (madeLoc as)
      (fun a a' ne l hl l' hl' same => ne ?_) (List.pairwise_reverse.mpr (nodup.imp fun h => Ne.symm h))
    obtain ⟨i, q, rfl, hq, rfl⟩ := madeLoc_some hl
    obtain ⟨j, q', rfl, hq', rfl⟩ := madeLoc_some hl'
    rw [tempLocs_inj distinct hq hq' same]
  have inTemps {l : Nat} (mem : l ∈ (madeBy 0 ⟨[], []⟩ ps).reverse.filterMap (madeLoc as)) :
      l ∈ tempLocs as := by
    obtain ⟨x, -, hx⟩ := List.mem_filterMap.mp mem
    obtain ⟨i, q, rfl, hq, rfl⟩ := madeLoc_some hx
    exact temp_mem_tempLocs hq
  unfold callEnd Interp.finishCall
  have turns : inTurn (turnsAfter 0 []) as = as := rfl
  rw [turns, writeBacks_none (destroy prog n) noBack]
  refine (dropEmptyRead prog n env t).bindExec ?_
  have drops (u : Machine) (same : u.store = t.store) :
      Executes (do
        dropMade (destroy prog n) (dropAll prog n env [·]) as (madeBy 0 ⟨[], []⟩ ps)
        dropAll prog n env []
        pure ()) u
        (fun _ s => s.size = t.store.size ∧ ∀ i, i ∉ tempLocs as → s[i]? = t.store[i]?) := by
    have gone := dropTemps noDeinit n (dropAll prog n env [·]) as (madeBy 0 ⟨[], []⟩ ps).reverse u
      (same ▸ tempsWhole) locsNodup
    refine Executes.bind gone fun _ s held => (dropEmptyRead prog n env s).bindExec (Executes.pure ?_)
    exact ⟨same ▸ held.1, fun i out => same ▸ held.2 i fun mem => out (inTemps mem)⟩
  cases discard with
  | false => exact drops t rfl
  | true => exact (result rfl).bind fun _ u same => drops u same

end MojoGrimoire.Soundness
