import MojoGrimoire.Check.KeepReads
import MojoGrimoire.Check.ListElementWrite

/-!
The mixed argument induction of #36 step 4 needs the change history
between locating a list element and loading the arguments. A copied
scalar element needs this too, even though it makes no borrow for
exclusivity. The recheck happens before the enclosing call records
its own changes. Only the argument checks contribute to this interval.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core CallInput TypeCleanup RootCleanup

/-- The actual run of argument matching and the successful recheck of
its locations, before any changes made by the outer call. -/
theorem checkExprAs_listRecheck {prog : Program} {s out : State} {f : Name} {sig : Signature}
    {args : List Expr} {asRef late arg : Bool} {target : Option Place} {t : Ty}
    (callee : callSig prog f = .ok sig)
    (ok : (checkExprAs prog asRef (.call f args) late target arg).run s = .ok (t, out)) :
    let fit := if (findStruct prog f).isSome then Fit.init (.struct f) else .call
    ∃ ks mid, (checkArgs prog fit f .call sig.params args sig.params.length args.length).run s =
      .ok (ks, mid) ∧ (recheckLocs prog ks).run mid = .ok ((), mid) := by
  have skip {α : Type} {act : CheckM α} {next : α → CheckM Ty}
      (run : (act >>= next).run s = .ok (t, out)) (reads : ReadOnly act) :
      ∃ a, (next a).run s = .ok (t, out) := by
    obtain ⟨a, mid, first, rest⟩ := bind_success run
    have same : mid = s := reads s mid a first
    exact ⟨a, same ▸ rest⟩
  rw [checkExprAs_call] at ok
  dsimp only at ok
  split at ok
  all_goals obtain ⟨_, ok⟩ := skip ok (resolve_callee_state _ _ _)
  case' h_1 => obtain ⟨_, ok⟩ := skip ok (type_first_state _ _ _ _)
  all_goals
    obtain ⟨_, ok⟩ := skip ok (Untouched.requireInPlace_readonly _ _)
    obtain ⟨_, ok⟩ := skip ok (reject_called_state _ _ _)
    rw [callee] at ok
    obtain ⟨_, ok⟩ := skip ok (Untouched.locationArgs_readonly _ _ _)
    obtain ⟨_, ok⟩ := skip ok Preserves.get
    obtain ⟨ks, mid, ordered, finished⟩ := bind_success ok
    rw [finishCall_eq, recheckArgs_eq] at finished
    obtain ⟨_, _, reads, _⟩ := bind_success finished
    obtain ⟨_, last, run, _⟩ := bind_success reads
    have same : last = mid := Untouched.recheckLocs_readonly prog ks mid last () run
    subst last
    exact ⟨ks, mid, order_ok _ _ _ _ _ _ _ ordered, run⟩

/-- At the root, a whole-list change invalidates every element. -/
theorem invalidates_listElement (x : Name) : invalidates (x, []) (x, [.listElem]) = true := by
  simp [invalidates]
  rfl

/-- Changing the whole list after locating one of its elements would
invalidate that location in reachable flow. -/
theorem requireUnchanged_listElement {prog : Program} {s out : State} {x : Name} {i : Expr}
    {v : VarState} {u : Ty} {k : Nat}
    (ok : (requireUnchanged prog (.index (.var x) i) k).run s = .ok ((), out))
    (live : s.live = true) (flow : s.phase = .flow)
    (found : s.vars.find? (·.name == x) = some v) (list : v.ty = .list u)
    (plain : ∀ os m sub tmp, v.access ≠ .alias os m sub tmp) :
    (x, []) ∉ s.changes.drop k := by
  intro hit
  have nonempty : (s.changes.drop k).isEmpty = false := by
    rw [List.isEmpty_eq_false_iff]
    exact List.ne_nil_of_mem hit
  have bad : (s.changes.drop k).any (invalidates · (x, [.listElem])) = true :=
    List.any_eq_true.mpr ⟨(x, []), hit, invalidates_listElement x⟩
  have get : (MonadState.get : CheckM State).run s = .ok (s, s) := rfl
  rw [requireUnchanged_eq, bind_value get] at ok
  simp only [nonempty, Bool.false_eq_true, ite_false,
    resolvePlace_local (p := .index (.var x) i) found plain, List.forIn_cons, bind_assoc] at ok
  rw [bind_value (shapeOf_listElement i found list)] at ok
  simp only [bad, ite_true, bind_assoc] at ok
  obtain ⟨_, _, rejected, _⟩ := bind_success ok
  simp [flowThrow_run, live, flow, show (Phase.flow == Phase.flow) = true from rfl] at rejected

/-- A direct list element among the argument locations is protected
from the mark on that location, even across intervening arguments. -/
theorem recheckLocs_listElement {prog : Program} {s out : State} {x : Name} {i : Expr}
    {v : VarState} {u : Ty} {k : Nat} {ks : List (List Place × Nat)}
    (ok : (recheckLocs prog ks).run s = .ok ((), out))
    (atMark : ([.index (.var x) i], k) ∈ ks)
    (live : s.live = true) (flow : s.phase = .flow)
    (found : s.vars.find? (·.name == x) = some v) (list : v.ty = .list u)
    (plain : ∀ os m sub tmp, v.access ≠ .alias os m sub tmp) :
    (x, []) ∉ s.changes.drop k := by
  have fixed : out = s := Untouched.recheckLocs_readonly prog ks s out () ok
  subst out
  induction ks with
  | nil => cases atMark
  | cons pair ks ih =>
    obtain ⟨ps, n⟩ := pair
    rw [recheckLocs_cons] at ok
    obtain ⟨_, mid, first, rest⟩ := bind_success ok
    rcases List.mem_cons.mp atMark with eq | tail
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
      rw [List.forM_eq_forM, List.forM_cons] at first
      obtain ⟨_, _, one, _⟩ := bind_success first
      obtain ⟨_, after, read, unchanged⟩ := bind_success one
      have same : after = s := read_readonly _ _ _ _ _ read
      subst after
      exact requireUnchanged_listElement unchanged live flow found list plain
    · have same : mid = s := (Untouched.recheckLocs_readonly prog ks mid s () rest).symm
      subst mid
      exact ih tail rest

/-- Both a read and a mutable argument mark the place after the
indices have been evaluated. -/
theorem checkArg_place_mark {prog : Program} {s out : State} {fit : Fit} {f : Name}
    {prm : Param} {p : Place} {l : List Place × Nat}
    (mode : prm.conv = .read ∨ prm.conv = .mutable)
    (ok : (checkArg prog fit f prm .call (.place p)).run s = .ok (l, out)) :
    l = ([p], out.changes.length) := by
  rw [checkArg_place] at ok
  obtain ⟨_, _, _, ok⟩ := bind_success ok
  rcases mode with read | mutable
  case' inl =>
    have no : (prm.conv == .mutable || prm.conv == .ref) = false := by rw [read]; rfl
    simp only [no, Bool.false_eq_true, ite_false] at ok
  case' inr =>
    simp only [mutable, BEq.rfl, Bool.true_or, ite_true] at ok
    obtain ⟨temp, _, _, ok⟩ := bind_success ok
    cases temp
    case' true =>
      rw [passIntElem_eq] at ok
      simp only [mutable, BEq.rfl, ite_true] at ok
      obtain ⟨_, _, _, ok⟩ := bind_success ok
      obtain ⟨_, _, _, ok⟩ := bind_success ok
  all_goals
    obtain ⟨_, mid, _, last⟩ := bind_success ok
    change Except.ok (ε := CheckError) (([p], mid.changes.length), mid) = .ok (l, out) at last
    cases last
    rfl

/-- A successful argument check splits at any boundary shared by
parameters and arguments. Diagnostic retries may use the remaining
arguments but do not change success, the marks or the state. -/
theorem checkArgs_split {prog : Program} {s out : State} {fit : Fit} {f : Name} {load : ArgLoad}
    {left right : List Param} {before after : List Expr} {n m : Nat} {ks : List (List Place × Nat)}
    (len : left.length = before.length)
    (ok : (checkArgs prog fit f load (left ++ right) (before ++ after) n m).run s = .ok (ks, out)) :
    ∃ mid pre post, (checkArgs prog fit f load left before n m).run s = .ok (pre, mid) ∧
      (checkArgs prog fit f load right after n m).run mid = .ok (post, out) ∧ ks = pre ++ post := by
  induction left generalizing before s ks with
  | nil =>
    have empty : before = [] := List.length_eq_zero_iff.mp len.symm
    subst before
    exact ⟨s, [], ks, by rw [checkArgs_nil]; rfl, ok, rfl⟩
  | cons prm left ih =>
    cases before with
    | nil => simp at len
    | cons a before =>
      simp only [List.length_cons, Nat.succ.injEq] at len
      rw [List.cons_append, List.cons_append, checkArgs_cons] at ok
      obtain ⟨l, next, head, rest⟩ := bind_success ok
      obtain ⟨tail, last, more, done⟩ := bind_success rest
      change Except.ok (ε := CheckError) (l :: tail, last) = .ok (ks, out) at done
      cases done
      obtain ⟨mid, pre, post, first, final, rfl⟩ := ih len more
      refine ⟨mid, l :: pre, post, ?_, final, rfl⟩
      rw [checkArgs_cons]
      rw [(bind_at (checkArg_agrees _ _ _ _ _ _ _ _) _ _), bind_value (checkArg_alone head), bind_value first]
      rfl

/-- At any position, split the checks around a pending element. In
reachable flow, the suffix has no recorded whole change to its list.
The list's binding is the one at recheck, so the surrounding argument
induction can supply it without restricting the syntax of other arguments. -/
theorem checkArgs_listElement {prog : Program} {s checked : State} {fit : Fit} {f x : Name}
    {left right : List Param} {before after : List Expr} {prm : Param} {i : Expr}
    {n m : Nat} {ks : List (List Place × Nat)}
    (len : left.length = before.length) (mode : prm.conv = .read ∨ prm.conv = .mutable)
    (ok : (checkArgs prog fit f .call (left ++ prm :: right)
      (before ++ .place (.index (.var x) i) :: after) n m).run s = .ok (ks, checked))
    (rechecked : (recheckLocs prog ks).run checked = .ok ((), checked)) :
    let p : Place := .index (.var x) i
    ∃ start, ∃ mid : State, ∃ pre post,
      (checkArgs prog fit f .call left before n m).run s = .ok (pre, start) ∧
      (checkArg prog fit f prm .call (.place p)).run start = .ok (([p], mid.changes.length), mid) ∧
      (checkArgs prog fit f .call right after n m).run mid = .ok (post, checked) ∧
      (checked.live = true → checked.phase = .flow → ∀ {v : VarState} {u : Ty},
        checked.vars.find? (·.name == x) = some v → v.ty = .list u →
        (∀ os m sub tmp, v.access ≠ .alias os m sub tmp) →
        (x, []) ∉ checked.changes.drop mid.changes.length) := by
  obtain ⟨start, pre, rest, first, more, rfl⟩ := checkArgs_split len ok
  rw [checkArgs_cons, argChecked_place] at more
  obtain ⟨l, mid, step, tail⟩ := bind_success more
  obtain ⟨post, last, final, done⟩ := bind_success tail
  have arg := checkArg_alone step
  obtain rfl := checkArg_place_mark mode arg
  change Except.ok (ε := CheckError) (_, last) = .ok (rest, checked) at done
  cases done
  refine ⟨start, mid, pre, post, first, arg, final, ?_⟩
  intro live flow v u found list plain
  exact recheckLocs_listElement rechecked (List.mem_append_right _ (.head _)) live flow found list plain

end MojoGrimoire.Check
