import MojoGrimoire.Check.ListPassing
import MojoGrimoire.Soundness.ListLenCheck
import MojoGrimoire.Soundness.StructArgument
import MojoGrimoire.Soundness.ScalarOrder

/-!
Borrowing list variables in a call. A successful argument check gives
the list's declared type and, in reachable flow, its initialization.
A mutable borrow also requires permission to change the variable.
For read-only list arguments these facts suffice through evaluation,
loading and binding, even for repeated and forwarded borrows.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- A list variable borrowed at the parameter's type. The caller's layout
rules out a reference alias. Only reachable flow proves initialization. -/
inductive CheckedListArg (s : Check.State) : Expr → Param → Prop where
  | root {v : VarState} {x name : Name} {c : Conv} {u : Ty}
      (borrow : c = .read ∨ c = .mutable) (elem : u = .int ∨ u = .bool)
      (found : s.vars.find? (·.name == x) = some v) (access : ScalarAccess v.access)
      (ty : v.ty = .list u) (init : Strict s → initialized v.uninit [] = true) :
      CheckedListArg s (.place (.var x)) ⟨c, name, .list u⟩

/-- A checked list variable contributes a whole-list location to the
exclusivity check of the call. -/
theorem CheckedListArg.borrow {s : Check.State} {a : Expr} {prm : Param}
    (h : CheckedListArg s a prm) : ∃ x, a = .place (.var x) ∧ ListBorrow s.vars x (a, prm) := by
  cases h with
  | root mode _ found access ty _ => exact ⟨_, rfl, .root found ty access.notAlias mode⟩

/-- A successful argument check matches the list variable to the parameter
and requires a changeable variable for a mutable borrow. -/
theorem checkListArgument {prog : Program} {s : Check.State} {L R : List Name} {P : List (Name × Ty)}
    {x name : Name} {c : Conv} {u : Ty} (mode : ScalarMode s) (locals : LocalVars L R P s.vars)
    (direct : x ∉ R) (borrow : c = .read ∨ c = .mutable) (elem : u = .int ∨ u = .bool)
    (fit : Fit) (f : Name) (load : ArgLoad) :
    let a := Expr.place (.var x)
    let prm : Param := ⟨c, name, .list u⟩
    CheckReads (checkArg prog fit f prm load a) s (fun l =>
      CheckedListArg s a prm ∧ l.1 = ScalarCheck.scalarPlaces a ∧
      (prm.conv = .mutable → ∃ y, a = .place (.var y)) ∧ MutArgChangeable s.vars a prm) := by
  dsimp only
  have read : CheckReads (checkExprAs prog true (.place (.var x))) s (fun t =>
      ∃ v, s.vars.find? (·.name == x) = some v ∧ ScalarAccess v.access ∧
        t = v.ty ∧ (Strict s → initialized v.uninit [] = true)) := by
    cases found : s.vars.find? (·.name == x) with
    | none =>
      intro changes t out ok
      rw [unknownVariable (s := {s with changes := changes}) found] at ok
      contradiction
    | some v =>
      have eq : v.name = x := eq_of_beq (List.find?_some (p := fun v : VarState => v.name == x) found)
      have access := locals.access (List.mem_of_find?_eq_some found) (eq ▸ direct)
      exact (listVarReads mode found access).weaken fun _ h => ⟨_, rfl, access, h⟩
  rcases borrow with rfl | rfl
  · rw [checkArg_readPlace]
    apply CheckReads.bind read
    rintro _ ⟨v, found, access, rfl, init⟩
    apply CheckReads.bind (ScalarCheck.expectSame fit _ _)
    intro _ ty
    exact CheckReads.bind (ScalarCheck.markReads s) fun _ _ =>
      CheckReads.pure _ ⟨.root (.inl rfl) elem found access ty init, rfl, fun _ => ⟨_, rfl⟩,
        fun m => nomatch m⟩
  · rw [checkArg_place]
    simp only [ScalarCheck.indicesOf_var, pure_bind, passPlace_mutable,
      intElemBool_var, Bool.false_eq_true, ite_false, bind_assoc]
    rw [ScalarCheck.scalarCheckVariableRead] at read
    apply CheckReads.bind read
    rintro _ ⟨v, found, access, rfl, init⟩
    apply CheckReads.bind (ScalarCheck.requireMutableReads (.var x) fit s)
    intro _ change
    apply CheckReads.bind (ScalarCheck.expectSame fit _ _)
    intro _ ty
    exact CheckReads.bind (ScalarCheck.markReads s) fun _ _ =>
      CheckReads.pure _ ⟨.root (.inr rfl) elem found access ty init, rfl, fun _ => ⟨_, rfl⟩,
        fun _ _ eq => by cases eq; exact change⟩

/-- An argument list of borrowed variables has matching arity and
matching list types. The read places stay in argument order. -/
theorem checkListArguments {prog : Program} {s : Check.State} {L R : List Name} {P : List (Name × Ty)}
    {args : List Expr} {params : List Param} (mode : ScalarMode s) (locals : LocalVars L R P s.vars)
    (direct : ∀ a ∈ args, ∃ x, a = .place (.var x) ∧ x ∉ R)
    (borrow : ∀ p ∈ params, (p.conv = .read ∨ p.conv = .mutable) ∧
      ∃ u, p.ty = .list u ∧ (u = .int ∨ u = .bool))
    (fit : Fit) (f : Name) (load : ArgLoad) (n m : Nat) :
    CheckReads (checkArgs prog fit f load params args n m) s (fun ls =>
      args.length = params.length ∧ (∀ a p, (a, p) ∈ args.zip params → CheckedListArg s a p) ∧
      ls.map Prod.fst = args.map ScalarCheck.scalarPlaces ∧ MutChangeable s.vars args params) := by
  refine (ScalarCheck.checkedArguments (CheckedListArg s) fit f load n m params args ?_ ?_).weaken ?_
  · intro a mem
    obtain ⟨x, rfl, -⟩ := direct a mem
    intros; simp
  · intro a p mem
    obtain ⟨ha, hp⟩ := List.of_mem_zip mem
    obtain ⟨x, rfl, plain⟩ := direct a ha
    obtain ⟨conv, name, ty⟩ := p
    obtain ⟨passing, u, eq, elem⟩ := borrow _ hp
    dsimp only at eq
    subst ty
    exact checkListArgument mode locals plain passing elem fit f load
  · exact fun _ ⟨len, typed, locs, _, change⟩ => ⟨len, typed, locs, MutChangeable.of_args change⟩

open Check.CallInput Check.TypeCleanup Check.RootCleanup in
/-- A resolved call, including one to a declared `len`, successfully
checks its arguments against its signature from the original state. -/
theorem checkArgs_of_call {prog : Program} {s out : Check.State} {f : Name} {sig : Signature}
    {args : List Expr} {asRef late arg : Bool} {target : Option Place} {t : Ty}
    (callee : callSig prog f = .ok sig)
    (ok : (checkExprAs prog asRef (.call f args) late target arg).run s = .ok (t, out)) :
    ∃ fit ks mid, (checkArgs prog fit f .call sig.params args sig.params.length args.length).run s =
      .ok (ks, mid) := by
  have after {act : CheckM Unit} {next : Unit → CheckM Ty}
      (run : (act >>= next).run s = .ok (t, out)) (reads : Check.CallInput.ReadOnly act) :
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
    exact ⟨_, _, _, order_ok _ _ _ _ _ _ _ ordered⟩

/-- In a resolved call on list variables, mutable arguments may change
and repeated arguments are both reads. Only the call supplies exclusivity. -/
theorem checkedListCall {prog : Program} {s out : Check.State} {f : Name} {sig : Signature}
    {args : List Expr} {asRef late arg : Bool} {target : Option Place} {t : Ty}
    {L R : List Name} {P : List (Name × Ty)} (mode : ScalarMode s) (locals : LocalVars L R P s.vars)
    (callee : callSig prog f = .ok sig)
    (ok : (checkExprAs prog asRef (.call f args) late target arg).run s = .ok (t, out))
    (direct : ∀ a ∈ args, ∃ x, a = .place (.var x) ∧ x ∉ R)
    (borrow : ∀ p ∈ sig.params, (p.conv = .read ∨ p.conv = .mutable) ∧
      ∃ u, p.ty = .list u ∧ (u = .int ∨ u = .bool)) :
    args.length = sig.params.length ∧
    (∀ a p, (a, p) ∈ args.zip sig.params → CheckedListArg s a p) ∧
    MutChangeable s.vars args sig.params ∧
    (args.zip sig.params).Pairwise fun a b => a.1 = b.1 → a.2.conv = .read ∧ b.2.conv = .read := by
  obtain ⟨fit, ks, mid, run⟩ := checkArgs_of_call callee ok
  obtain ⟨-, len, typed, -, change⟩ := checkListArguments mode locals direct borrow fit f .call
    _ _ s.changes ks mid run
  refine ⟨len, typed, change, (checkExprAs_listArgumentsApart callee ok).imp_of_mem ?_⟩
  intro a b ha hb apart eq
  obtain ⟨x, left, one⟩ := (typed _ _ ha).borrow
  obtain ⟨y, right, two⟩ := (typed _ _ hb).borrow
  rw [left, right] at eq
  cases eq
  exact apart _ one two

/-- For read-only list variables, evaluating all the arguments locates
one cell per parameter, in order, and makes no temporary. -/
theorem evalArgs_listReads {prog : Program} {s : Check.State} {env : Env} {m : Machine} {building : Bool}
    (strict : Strict s) (frame : ScalarFrame prog m.store s.vars env building) :
    ∀ (params : List Param) (args : List Expr) (acc : List Pending) (fuel : Nat),
      args.length = params.length → (∀ p ∈ params, p.conv = .read) →
      (∀ a p, (a, p) ∈ args.zip params → CheckedListArg s a p) →
      RunsAs (evalArgs prog fuel env params args acc) m (fun ps after => after = m ∧ ∃ actual,
        ps = acc.reverse ++ actual.map Pending.arg ∧ actual.length = params.length ∧
        (∀ p a, (p, a) ∈ params.zip actual → ArgAt prog env m.store p a) ∧
        argLocs params actual = [] ∧ tempLocs actual = [])
  | _, _, _, 0, _, _, _ => fun _ => True.intro
  | [], [], _, _ + 1, _, _, _ =>
    argsDone ⟨rfl, [], by simp, rfl, by simp, rfl, rfl⟩
  | [], _ :: _, _, _ + 1, len, _, _ | _ :: _, [], _, _ + 1, len, _, _ => by simp at len
  | prm :: tail, a :: rest, acc, n + 1, len, read, typed => by
    have conv := read prm (.head _)
    cases typed a prm (by simp) with
    | @root v x name c u _ elem found access ty init =>
      change c = .read at conv
      subst c
      obtain ⟨loc, arg, prepared⟩ := prepareArg_readList frame found access ty elem (init strict)
        n name (evalOperand prog n env) (evalResult prog n env ·)
        (fun a => match (generalizing := false) n with
          | 0 => fail .outOfFuel
          | k + 1 => evalResult prog k env a)
      refine argsOrder (P := fun p after => p = .arg (.place ⟨loc, []⟩) ∧ after = m)
        (prepared.bindRuns ?_) ?_
      · rw [intElemArg_var]
        exact RunsAs.pure ⟨rfl, rfl⟩
      rintro p after ⟨rfl, rfl⟩
      refine (evalArgs_listReads strict frame tail rest (_ :: acc) n (by simpa using len)
        (fun q mem => read q (.tail _ mem)) (fun b q mem => typed b q (by simp [mem]))).weaken ?_
      rintro ps machine ⟨same, actual, rfl, length, each, locs, temps⟩
      refine ⟨same, .place ⟨loc, []⟩ :: actual, by simp, by simp [length], ?_,
        by simp [argLocs, locs], by simp [tempLocs, temps]⟩
      intro q b mem
      simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at mem
      rcases mem with ⟨rfl, rfl⟩ | mem
      · exact arg
      · exact each _ _ mem

/-- A resolved call on read-only list variables in reachable flow has
valid parameter cells after evaluating, loading and binding its arguments.
The same list may be passed repeatedly or forwarded by a parameter. -/
theorem bindCheckedListReads {prog : Program} {s out : Check.State} {f : Name} {sig : Signature}
    {args : List Expr} {asRef late arg : Bool} {target : Option Place} {t : Ty}
    {L R : List Name} {P : List (Name × Ty)} {m : Machine} {env : Env} {building : Bool}
    (mode : ScalarMode s) (strict : Strict s) (locals : LocalVars L R P s.vars)
    (callee : callSig prog f = .ok sig)
    (ok : (checkExprAs prog asRef (.call f args) late target arg).run s = .ok (t, out))
    (frame : ScalarFrame prog m.store s.vars env building) (fuel bindFuel : Nat)
    (direct : ∀ a ∈ args, ∃ x, a = .place (.var x) ∧ x ∉ R)
    (params : ∀ p ∈ sig.params, p.conv = .read ∧ ∃ u, p.ty = .list u ∧ (u = .int ∨ u = .bool)) :
    Executes (do
      let pending ← evalArgs prog fuel env sig.params args
      let actual ← loadArgs prog fuel env pending
      bindParams prog bindFuel sig.params actual) m (fun inner store => ParamCells prog sig.params store inner) := by
  obtain ⟨len, typed, -⟩ := checkedListCall mode locals callee ok direct
    (fun p mem => ⟨.inl (params p mem).1, (params p mem).2⟩)
  have read := fun p mem => (params p mem).1
  refine RunsAs.executes ((evalArgs_listReads strict frame sig.params args [] fuel len read typed).bind ?_)
  rintro ps after ⟨same, actual, rfl, length, each, locs, temps⟩
  subst after
  have loads : ∀ p ∈ actual.map Pending.arg, PendingLoads m.store p := by
    intro p mem
    obtain ⟨_, -, rfl⟩ := List.mem_map.mp mem
    trivial
  have loaded := loadArgs_loads loads prog fuel env
  simp only [List.map_map, show pendingValue m.store ∘ Pending.arg = id from rfl, List.map_id] at loaded
  refine loaded.bindRuns ((bindParams_scalar bindFuel m ?_ length each ?_ ?_ ?_ ?_).runs.weaken ?_)
  · intro p mem
    simp [read p mem]
  · simp [locs]
  · simp [temps]
  · simp [temps]
  · simp [temps]
  · exact fun _ _ h => h.1

end MojoGrimoire.Soundness
