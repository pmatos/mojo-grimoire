import MojoGrimoireProofs.Check.KeepSimple
import MojoGrimoireProofs.Check.ArgOrderFacts
import MojoGrimoireProofs.Check.KeepReads
import MojoGrimoireProofs.Check.ListElementWrite
import MojoGrimoireProofs.Check.RefPassing

/-!
Passing overlapping parts of a variable to a call (#34). A field
path can pass through several structs. For two direct borrows of
the same variable, one path being a prefix of the other is enough
to force both to be reads. The same argument applies to lists.
-/

namespace MojoGrimoire.Check
open MojoGrimoire.Core CallInput TypeCleanup RootCleanup

/-- A direct place passed by location to a read or mutable
parameter contributes exactly one location with the same shape. -/
theorem locationArgs_direct {prog : Program} {s : State} {prm : Param} {p : Place} {path : Shape}
    (mode : prm.conv = .read ∨ prm.conv = .mutable) (borrow : passedByValue prog prm = false)
    (direct : resolvePlace s.vars p = [p])
    (int : (intElemBool prog p).run s = .ok (false, s))
    (shape : (placeShape prog p).run s = .ok (some path, s)) :
    (locationArgs prog [prm] [.place p]).run s =
      .ok ([{ conv := prm.conv, place := p, places := [p], shapes := [some path] }], s) := by
  have get : (MonadState.get : CheckM State).run s = .ok (s, s) := rfl
  rw [locationArgs_cons, locationArgs_nil, pure_bind]
  simp only [borrow, Bool.false_eq_true, ite_false, bind_value int, Bool.and_false]
  rw [passedPlace_eq, bind_assoc, bind_value get, direct]
  simp only [List.mapM_cons, List.mapM_nil, subscriptsMutable_eq, mayChange_eq,
    bind_assoc, bind_value shape, pure_bind]
  split <;> rcases mode with h | h <;> simp [h, findVar_run] <;> rfl

/-- Locating the arguments of a call adds each argument's locations
before those of the remaining arguments. -/
theorem locationArgs_prepend (prog : Program) (prm : Param) (ps : List Param) (a : Expr) (args : List Expr) :
    locationArgs prog (prm :: ps) (a :: args) = (do
      let rest ← locationArgs prog ps args
      let first ← locationArgs prog [prm] [a]
      pure (first ++ rest)) := by
  rw [locationArgs_cons, locationArgs_cons, locationArgs_nil, pure_bind]
  congr 1
  funext rest
  split
  · simp
  split
  · simp
  split
  · simp only [bind_assoc]
    congr 1
    funext b
    split <;> simp
  simp only [bind_assoc]
  congr 1
  funext r
  split <;> simp

/-- Select any arguments in order, each contributing one location when
taken alone. Those locations occur in that order in the full call. -/
theorem locationArgs_selected {prog : Program} {s out : State} {ps : List Param} {args : List Expr}
    {locs : List PassedLoc} (run : (locationArgs prog ps args).run s = .ok (locs, out))
    (selected : List ((Expr × Param) × PassedLoc))
    (sub : (selected.map Prod.fst).Sublist (args.zip ps))
    (each : ∀ a l, (a, l) ∈ selected →
      (locationArgs prog [a.2] [a.1]).run s = .ok ([l], s)) :
    (selected.map Prod.snd).Sublist locs := by
  induction ps generalizing args locs out selected with
  | nil =>
    simp at sub
    simp [sub]
  | cons prm ps ih =>
    cases args with
    | nil =>
      simp at sub
      simp [sub]
    | cons a args =>
      rw [locationArgs_prepend] at run
      obtain ⟨rest, mid, tail, run⟩ := bind_success run
      have same : mid = s := Untouched.locationArgs_readonly prog ps args s mid rest tail
      subst mid
      obtain ⟨first, last, head, done⟩ := bind_success run
      change Except.ok (ε := CheckError) (first ++ rest, last) = .ok (locs, out) at done
      cases done
      rw [List.zip_cons_cons, List.sublist_cons_iff] at sub
      rcases sub with skip | ⟨_, eq, sub⟩
      · exact List.sublist_append_of_sublist_right (ih tail selected skip each)
      cases selected with
      | nil => simp
      | cons pair more =>
        obtain ⟨arg, l⟩ := pair
        simp only [List.map_cons, List.cons.injEq] at eq
        obtain ⟨rfl, rfl⟩ := eq
        rw [each _ _ (.head _)] at head
        cases head
        exact (ih tail more sub (fun b o h => each b o (.tail _ h))).cons_cons _

/-- A direct mutable location cannot overlap another argument
along a prefix of the same path. -/
theorem checkExclusive_direct {locs : List PassedLoc} {s out : State}
    (ok : (checkExclusive locs).run s = .ok ((), out)) {pre post : List PassedLoc} {l o : PassedLoc}
    (split : locs = pre ++ l :: post) (other : o ∈ pre ++ post)
    (mutable : l.conv = .mutable) (direct : l.lent = false)
    {a b : Place} {x : Name} {p q : List ShapeStep}
    (left : (a, some (x, p)) ∈ l.located) (right : (b, some (x, q)) ∈ o.located)
    (over : p.isPrefixOf q = true ∨ q.isPrefixOf p = true) : False := by
  have apart := RefFacts.checkExclusive_apart ok split other mutable _ left _ right
  rcases over with pre | pre <;> simp [clashes, shapesOverlap, direct, pre] at apart

/-- Two selected direct borrows with overlapping shapes and the
same variable must both be reads, whichever occurs first. -/
theorem directArguments_read {prog : Program} {s mid checked out : State} {ps : List Param}
    {args : List Expr} {locs : List PassedLoc} {a b : Expr × Param} {x : Name}
    {p q : Place} {path path' : List ShapeStep}
    (located : (locationArgs prog ps args).run s = .ok (locs, mid))
    (ok : (checkExclusive locs).run checked = .ok ((), out))
    (sub : [a, b].Sublist (args.zip ps))
    (mode : a.2.conv = .read ∨ a.2.conv = .mutable) (mode' : b.2.conv = .read ∨ b.2.conv = .mutable)
    (left : (locationArgs prog [a.2] [a.1]).run s =
      .ok ([{ conv := a.2.conv, place := p, places := [p], shapes := [some (x, path)] }], s))
    (right : (locationArgs prog [b.2] [b.1]).run s =
      .ok ([{ conv := b.2.conv, place := q, places := [q], shapes := [some (x, path')] }], s))
    (over : path.isPrefixOf path' = true ∨ path'.isPrefixOf path = true) :
    a.2.conv = .read ∧ b.2.conv = .read := by
  let l : PassedLoc := { conv := a.2.conv, place := p, places := [p], shapes := [some (x, path)] }
  let o : PassedLoc := { conv := b.2.conv, place := q, places := [q], shapes := [some (x, path')] }
  have here : (p, some (x, path)) ∈ l.located := .head _
  have there : (q, some (x, path')) ∈ o.located := .head _
  have pair : [l, o].Sublist locs := by
    refine locationArgs_selected located [(a, l), (b, o)] sub ?_
    intro arg loc mem
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at mem
    rcases mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact left
    · exact right
  obtain ⟨before, after, split, inL, rest⟩ := List.cons_sublist_iff.mp pair
  obtain ⟨pre, mid, pos⟩ := List.append_of_mem inL
  obtain ⟨post, tail, pos'⟩ := List.append_of_mem (List.mem_of_cons_sublist rest)
  constructor
  · refine mode.resolve_right fun mutable => ?_
    have atL : locs = pre ++ l :: (mid ++ after) := by
      rw [split, pos, List.append_assoc, List.cons_append]
    exact checkExclusive_direct ok atL
      (List.mem_append_right _ (List.mem_append_right _ (List.mem_of_cons_sublist rest)))
      mutable rfl here there over
  · refine mode'.resolve_right fun mutable => ?_
    have atO : locs = (before ++ post) ++ o :: tail := by rw [split, pos', List.append_assoc]
    exact checkExclusive_direct ok atO (List.mem_append_left _ (List.mem_append_left _ inL))
      mutable rfl there here over.symm

/-- After validating a call, its locations and argument checks
start at entry and its exclusivity check succeeds on those locations. -/
theorem checkExprAs_arguments {prog : Program} {s out : State} {f : Name} {sig : Signature}
    {args : List Expr} {asRef late arg : Bool} {target : Option Place} {t : Ty}
    (callee : callSig prog f = .ok sig)
    (ok : (checkExprAs prog asRef (.call f args) late target arg).run s = .ok (t, out)) :
    ∃ locs fit ks mid, (locationArgs prog sig.params args).run s = .ok (locs, s) ∧
      (checkArgs prog fit f .call sig.params args sig.params.length args.length).run s = .ok (ks, mid) ∧
      (checkExclusive locs).run mid = .ok ((), mid) := by
  have after {act : CheckM Unit} {next : Unit → CheckM Ty}
      (run : (act >>= next).run s = .ok (t, out)) (reads : ReadOnly act) :
      (next ()).run s = .ok (t, out) := by
    obtain ⟨_, mid, first, rest⟩ := bind_success run
    have same : mid = s := reads s mid () first
    exact same ▸ rest
  rw [checkExprAs_call] at ok
  dsimp only at ok
  split at ok
  all_goals replace ok := after ok (resolve_callee_state _ _ _)
  case' h_1 => replace ok := after ok (type_first_state _ _ _ _)
  all_goals
    replace ok := after ok (Untouched.requireInPlace_readonly _ _)
    replace ok := after ok (reject_called_state _ _ _)
    rw [callee] at ok
    obtain ⟨locs, mid, located, ok⟩ := bind_success ok
    have same : mid = s := Untouched.locationArgs_readonly prog sig.params _ s mid locs located
    subst mid
    obtain ⟨_, _, atGet, ok⟩ := bind_success ok
    change Except.ok (ε := CheckError) (s, s) = _ at atGet
    cases atGet
    obtain ⟨_, _, ordered, _⟩ := bind_success ok
    rw [callOrder_eq] at ordered
    obtain ⟨_, initial, passed, ordered⟩ := bind_success ordered
    have entry : initial = s := Untouched.Preserves.rejectMisfit (observe := id) _ _ s initial () passed
    subst initial
    obtain ⟨_, checked, matched, ordered⟩ := bind_success ordered
    obtain ⟨_, u, exclusive, _⟩ := bind_success ordered
    have same : u = checked := exclusive_state locs [] checked u () exclusive
    subst u
    exact ⟨_, _, _, _, located, matched, exclusive⟩

/-- A call used as a statement validates the call itself at the
starting state. For plain arguments it leaves the variables and
reachability unchanged. -/
theorem checkStmt_directCall {prog : Program} {caller : FunDecl} {s out : State}
    {f : Name} {args : List Expr} (plain : Untouched.plainArgs args = true)
    (ok : (checkStmt prog caller (.expr (.call f args))).run s = .ok ((), out)) :
    out.vars = s.vars ∧ out.live = s.live ∧
      ∃ asRef t last, (checkExprAs prog asRef (.call f args)).run s = .ok (t, last) := by
  rw [checkStmt_expr] at ok
  have kept := Untouched.checkSimple_expr_vars prog caller (e := .call f args) (by
    simp only [Untouched.plainExpr, plain])
  refine ⟨kept.vars _ _ _ ok, kept.live _ _ _ ok, ?_⟩
  rw [checkSimple_expr] at ok
  obtain ⟨_, mid, setter, rest⟩ := bind_success ok
  have same : mid = s := Untouched.checkSetter_readonly prog _ _ _ _ setter
  subst mid
  obtain ⟨_, mid, dead, rest⟩ := bind_success rest
  have same : mid = s := Untouched.deadCall_readonly prog _ _ _ _ dead
  subst mid
  obtain ⟨_, _, run, _⟩ := bind_success rest
  exact ⟨_, _, _, run⟩

/-- Struct lookup for a direct field chain uses the first declaration
of the given name. -/
theorem findStruct_table (prog : Program) (s : Name) :
    findStruct prog s = prog.structs.find? (·.name == s) := rfl

/-- An ordinary function found by name is the selected callee. -/
theorem findCallee_direct {prog : Program} {f : Name} {fd : FunDecl}
    (found : prog.funs.find? (·.name == f) = some fd) : findCallee prog f = some fd := by
  simp [findCallee, findFun, found]

end MojoGrimoire.Check
