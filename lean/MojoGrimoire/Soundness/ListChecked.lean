import MojoGrimoire.Check.ListPassing
import MojoGrimoire.Soundness.ListLenCheck
import MojoGrimoire.Soundness.StructArgument
import MojoGrimoire.Soundness.ScalarOrder

/-!
Borrowing list variables in a call. A successful argument check gives
the list's declared type and, in reachable flow, its initialization.
A mutable borrow also requires permission to change the variable.
For calls on list variables these facts suffice through evaluation,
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
    apply CheckReads.bind (ScalarCheck.expectSame fit _ _ (fnConverts_list _ _))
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
    apply CheckReads.bind (ScalarCheck.expectSame fit _ _ (fnConverts_list _ _))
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
  obtain ⟨⟨fit, ks, mid, run⟩, exclusive⟩ := checkExprAs_listArguments callee ok
  obtain ⟨-, len, typed, -, change⟩ := checkListArguments mode locals direct borrow fit f .call
    _ _ s.changes ks mid run
  refine ⟨len, typed, change, exclusive.imp_of_mem ?_⟩
  intro a b ha hb apart eq
  obtain ⟨x, left, one⟩ := (typed _ _ ha).borrow
  obtain ⟨y, right, two⟩ := (typed _ _ hb).borrow
  rw [left, right] at eq
  cases eq
  exact apart _ one two

/-- If two arguments borrow the same caller cell, both are reads.
The call rules out repeating a mutable variable. Different variables
at that root must both be read-only in the caller's frame. -/
theorem ScalarFrame.rootBorrow_reads {prog store vars env building} {v w : VarState}
    {a b : Conv} {i j : Nat} (frame : ScalarFrame prog store vars env building)
    (hv : v ∈ vars) (hw : w ∈ vars)
    (left : env.lookup v.name = some (varBinding i v)) (right : env.lookup w.name = some (varBinding j w))
    (first : a = .read ∨ v.access.canChange = true) (second : b = .read ∨ w.access.canChange = true)
    (repeated : v.name = w.name → a = .read ∧ b = .read) (same : i = j) :
    a = .read ∧ b = .read := by
  by_cases eq : v.name = w.name
  · exact repeated eq
  have reads := frame.apart v hv w hw eq _ _ left right rfl rfl ⟨same, .inl List.nil_prefix⟩
  exact ⟨first.resolve_right (fun change => canChange_readOnly change reads.1),
    second.resolve_right (fun change => canChange_readOnly change reads.2)⟩

/-- After binding the remaining parameters, a borrowed list binds
directly to its root. The store is unchanged even for a mutable borrow. -/
theorem bindParams_listRoot {prog : Program} {fuel loc : Nat} {m : Machine} {es : List Value}
    {tail : List Param} {actual : List Arg} {inner : Env} {prm : Param}
    (borrow : prm.conv = .read ∨ prm.conv = .mutable)
    (slot : m.store[loc]? = some (.list es))
    (rest : ReadOnly (bindParams prog fuel tail actual) m inner) :
    ReadOnly (bindParams prog fuel (prm :: tail) (.place ⟨loc, []⟩ :: actual)) m
      ((prm.name, ⟨⟨loc, []⟩, false, prm.ty, false⟩) :: inner) := by
  obtain ⟨notOut, notOwned⟩ : (prm.conv == .out) = false ∧ (prm.conv == .owned) = false := by
    rcases borrow with h | h <;> simp [h]
  rw [bindParams]
  simp only [notOut, notOwned, Bool.false_eq_true, ↓reduceIte]
  apply rest.bind
  apply ((readListRoot slot).bind (f := fun _ => pure ()) (ReadOnly.pure () m)).bind
  simp only [pure_bind]
  exact ReadOnly.pure _ _

/-- Evaluation and binding on list variables use the same caller cells.
Keep each binding's origin so that a preceding argument can use the
call's exclusivity condition, even across intervening arguments. -/
theorem evalArgs_listBorrows {prog : Program} {s : Check.State} {env : Env} {m : Machine} {building : Bool}
    (strict : Strict s) (frame : ScalarFrame prog m.store s.vars env building) (bindFuel : Nat) :
    ∀ (params : List Param) (args : List Expr) (acc : List Pending) (fuel : Nat),
      args.length = params.length →
      (∀ a p, (a, p) ∈ args.zip params → CheckedListArg s a p) →
      MutChangeable s.vars args params →
      (args.zip params).Pairwise (fun a b => a.1 = b.1 → a.2.conv = .read ∧ b.2.conv = .read) →
      RunsAs (evalArgs prog fuel env params args acc) m (fun ps after => after = m ∧ ∃ inner : Env,
        let actual := inner.map fun b => Arg.place b.2.ref
        ps = acc.reverse ++ actual.map Pending.arg ∧
        ReadOnly (bindParams prog bindFuel params actual) m inner ∧ ParamCells prog params m.store inner ∧
        ∀ q b, (q, b) ∈ params.zip inner → ∃ v ∈ s.vars,
          (.place (.var v.name), q) ∈ args.zip params ∧
          env.lookup v.name = some (varBinding b.2.ref.loc v) ∧ (q.conv = .read ∨ v.access.canChange = true))
  | _, _, _, 0, _, _, _, _ => fun _ => True.intro
  | [], [], _, _ + 1, _, _, _, _ =>
    argsDone ⟨rfl, [], by simp, ReadOnly.pure _ _, ParamCells.nil _ _, by simp⟩
  | [], _ :: _, _, _ + 1, len, _, _, _ | _ :: _, [], _, _ + 1, len, _, _, _ => by simp at len
  | prm :: tail, a :: rest, acc, n + 1, len, typed, change, exclusive => by
    cases typed a prm (by simp) with
    | @root v x name c u borrow elem found access ty init =>
      have key : v.name = x := eq_of_beq (List.find?_some (p := fun v : VarState => v.name == x) found)
      subst x
      obtain ⟨loc, es, lookup, slot, complete⟩ := frame.lookupList found access ty (init strict)
      have allowed : c = .read ∨ v.access.canChange = true := borrow.imp_right fun mutable =>
        change _ (by simp [mutNames, mutable]) _ found
      rw [List.zip_cons_cons, List.pairwise_cons] at exclusive
      refine argsOrder (P := fun p after => p = .arg (.place ⟨loc, []⟩) ∧ after = m)
        ((prepareArg_listRoot lookup borrow prog n m name u _ _ _).bindRuns ?_) ?_
      · rw [intElemArg_var]
        exact RunsAs.pure ⟨rfl, rfl⟩
      rintro p after ⟨rfl, rfl⟩
      refine (evalArgs_listBorrows strict frame bindFuel tail rest (_ :: acc) n (by simpa using len)
        (fun b q mem => typed b q (by simp [mem]))
        (fun y mem => change y (by simp [mutNames, mem])) exclusive.2).weaken ?_
      rintro ps machine ⟨same, inner, rfl, bound, cells, origins⟩
      have mem := List.mem_of_find?_eq_some found
      let first : Name × Binding := (name, ⟨⟨loc, []⟩, false, .list u, false⟩)
      refine ⟨same, first :: inner, by simp [first], bindParams_listRoot borrow slot bound, ?_, ?_⟩
      · have full : LocalValue (.list u) (.list es) := .list elem complete
        refine cells.cons rfl ⟨loc, []⟩ (.list es) ?_ (by rwa [partAt_root]) (full.param prog)
          (.inl rfl) (fun q b h overlap => ?_)
        · rcases borrow with rfl | rfl <;> rfl
        obtain ⟨w, hw, pair, right, second⟩ := origins q b h
        exact frame.rootBorrow_reads mem hw lookup right allowed second
          (fun eq => exclusive.1 _ pair (by simp [eq])) overlap.1
      · intro q b h
        simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩ | h
        · exact ⟨v, mem, .head _, lookup, allowed⟩
        obtain ⟨w, hw, pair, right, second⟩ := origins q b h
        exact ⟨w, hw, .tail _ pair, right, second⟩

/-- Evaluating, loading and binding a checked call on list variables
leaves the store unchanged and gives valid parameter cells. A mutable
borrow has its own cell, even when other parameters share a list. -/
theorem bindCheckedListBorrows {prog : Program} {s out : Check.State} {f : Name} {sig : Signature}
    {args : List Expr} {asRef late arg : Bool} {target : Option Place} {t : Ty}
    {L R : List Name} {P : List (Name × Ty)} {m : Machine} {env : Env} {building : Bool}
    (mode : ScalarMode s) (strict : Strict s) (locals : LocalVars L R P s.vars)
    (callee : callSig prog f = .ok sig)
    (ok : (checkExprAs prog asRef (.call f args) late target arg).run s = .ok (t, out))
    (frame : ScalarFrame prog m.store s.vars env building) (fuel bindFuel : Nat)
    (direct : ∀ a ∈ args, ∃ x, a = .place (.var x) ∧ x ∉ R)
    (params : ∀ p ∈ sig.params, (p.conv = .read ∨ p.conv = .mutable) ∧
      ∃ u, p.ty = .list u ∧ (u = .int ∨ u = .bool)) :
    Executes (do
      let pending ← evalArgs prog fuel env sig.params args
      let actual ← loadArgs prog fuel env pending
      bindParams prog bindFuel sig.params actual) m
      (fun inner store => store = m.store ∧ ParamCells prog sig.params store inner) := by
  obtain ⟨len, typed, change, exclusive⟩ := checkedListCall mode locals callee ok direct params
  refine RunsAs.executes ((evalArgs_listBorrows strict frame bindFuel sig.params args [] fuel
    len typed change exclusive).bind ?_)
  rintro ps after ⟨same, inner, rfl, bound, cells, -⟩
  subst after
  let actual := inner.map fun b => Arg.place b.2.ref
  have loads : ∀ p ∈ actual.map Pending.arg, PendingLoads m.store p := by
    intro p mem
    obtain ⟨_, -, rfl⟩ := List.mem_map.mp mem
    trivial
  have loaded := loadArgs_loads loads prog fuel env
  simp only [List.map_map, show pendingValue m.store ∘ Pending.arg = id from rfl, List.map_id] at loaded
  exact loaded.bindRuns (bound.runs.weaken fun _ _ ⟨rfl, rfl⟩ => ⟨rfl, cells⟩)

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
  exact (bindCheckedListBorrows mode strict locals callee ok frame fuel bindFuel direct
    (fun p mem => ⟨.inl (params p mem).1, (params p mem).2⟩)).weaken fun _ _ h => h.2

end MojoGrimoire.Soundness
