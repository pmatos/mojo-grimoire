import MojoGrimoire.Check.Quick.OriginBatch

/-!
A call with only immutable locations cannot have an exclusivity conflict.
It still owes any error of a shared origin or view. Prove that the probes
we omit cannot fail or change the state, even in an ill-typed program.
-/

namespace MojoGrimoire.Check.Probe

open MojoGrimoire.Core

private theorem shape (prog : Program) (s : State) (q : Place) :
    ∃ a, (shapeOf prog q).run s = .ok (a,s) := by
  match q with
  | .var _ | .deref .. => rw [shapeOf]; exact ⟨_, rfl⟩
  | .transferred p => rw [shapeOf]; exact shape prog s p
  | .field p _ =>
    obtain ⟨_,h⟩ := shape prog s p
    rw [shapeOf, StateT.run_bind, h]
    exact ⟨_,rfl⟩
  | .index p _ =>
    obtain ⟨_,h⟩ := shape prog s p
    rw [shapeOf, StateT.run_bind, h]
    rcases place prog p s s rfl with ⟨_,ht,_⟩ | ⟨_,ht,_⟩ <;>
      simp only [bind, StateT.bind, StateT.run, Except.bind, tryCatch, MonadExceptOf.tryCatch,
        tryCatchThe, Except.tryCatch] at ht ⊢ <;> rw [ht] <;> exact ⟨_,rfl⟩

private theorem shapes (prog : Program) (s : State) (ps : List Place) :
    ∃ a, (ps.mapM (placeShape prog)).run s = .ok (a,s) := by
  induction ps with
  | nil => simp only [List.mapM_nil]; exact ⟨_,rfl⟩
  | cons p ps ih =>
    obtain ⟨a,ha⟩ := shape prog s p
    have one : (placeShape prog p).run s = .ok (some a,s) := by
      change tryCatch ((shapeOf prog p >>= fun u => pure (some u)).run s) _ = _
      rw [StateT.run_bind, ha]
      rfl
    obtain ⟨_,hs⟩ := ih
    simp only [List.mapM_cons, StateT.run_bind, one]
    dsimp only [bind, Except.bind]
    rw [hs]
    exact ⟨_,rfl⟩

private def Quiet (ls : List PassedLoc) : Prop :=
  ∀ l ∈ ls, (l.conv == .mutable) = false ∧ l.misfit = none

private theorem exclusive (ls : List PassedLoc) (h : Quiet ls) : checkExclusive ls = pure () := by
  have clean : ls.findSome? (·.misfit) = none := by
    induction ls with
    | nil => rfl
    | cons l ls ih =>
      rw [List.findSome?_cons, (h l (.head _)).2]
      exact ih fun o ho => h o (.tail _ ho)
  have go (seen : List PassedLoc) : checkExclusive.go ls seen = pure () := by
    induction ls generalizing seen with
    | nil => rfl
    | cons l ls ih =>
      simp only [checkExclusive.go, (h l (.head _)).1, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      apply ih (fun o ho => h o (.tail _ ho))
      rw [List.findSome?_cons, (h l (.head _)).2] at clean
      exact clean
  simp only [checkExclusive, clean, go]

private theorem quietCall (ls : List PassedLoc) (h : Quiet ls) (f : Name) (ps : List Param) :
    Quiet (callLocations f ps ls) := by
  have mapped : Quiet (ls.map (·.passedTo f)) := by
    intro l hl
    obtain ⟨o,ho,rfl⟩ := List.mem_map.mp hl
    exact h o ho
  cases ps with
  | nil => exact mapped
  | cons p ps =>
    unfold callLocations
    dsimp only
    split
    · exact fun o ho => mapped o (List.mem_filter.mp ho).1
    · exact mapped

/-- All four possibilities are checked since mutability can depend on the caller. -/
private def quietParam (p : Param) : Bool :=
  !holdsPointer p.ty && !takesView p &&
    [true, false].all fun b => !(viewConv p b == .mutable) && (viewMisfit p b).isNone

private theorem quietView {p : Param} (hp : quietParam p) (l : PassedLoc) (vars : List VarState)
    (r : Result) {ls : List PassedLoc} (h : Quiet ls) : Quiet (l.asView p vars r :: ls) := by
  have both (b : Bool) : (viewConv p b == .mutable) = false ∧ viewMisfit p b = none := by
    have ok := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hp).2 b (by cases b <;> simp)
    simpa using ok
  intro o ho
  rcases List.mem_cons.mp ho with rfl | m
  · exact ⟨(both _).1, (both _).2⟩
  · exact h o m

private def simple (ns : Names) (e : Expr) : Bool :=
  match e with
  | .place p => !(ns.find (splitPlace p).1).any (·.access matches .alias ..)
  | .transfer .. | .withDrops .. => false
  | _ => true

private def quietArgs (ns : Names) : List Param → List Expr → Bool
  | p :: ps, e :: es => (quietParam p && simple ns e) && quietArgs ns ps es
  | _, _ => true

private theorem runOk {α β : Type} {x : CheckM α} {s : State} {a : α}
    (h : x.run s = .ok (a,s)) (k : α → CheckM β) :
    (x >>= k).run s = (k a).run s := by rw [StateT.run_bind, h]; rfl

private theorem quietArgs_ok (prog : Program) (ns : Names) (s : State) (same : ns.vars = s.vars)
    (ps : List Param) (es : List Expr) (ok : quietArgs ns ps es) :
    ∃ ls, (locationArgs prog ps es).run s = .ok (ls,s) ∧ Quiet ls := by
  match ps, es with
  | [], _ | _ :: _, [] => simp only [locationArgs]; exact ⟨[],rfl,by simp [Quiet]⟩
  | p :: ps, e :: es =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨hp,he⟩ := Bool.and_eq_true_iff.mp head
    obtain ⟨ls,hl,hq⟩ := quietArgs_ok prog ns s same ps es tail
    obtain ⟨ptr,view⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hp).1
    have point : pointerLocs prog p e = pure [] := by simp only [pointerLocs, ptr, ↓reduceIte]
    rw [locationArgs, point, pure_bind, runOk hl]
    dsimp only [List.nil_append]
    obtain ⟨r,hr,_⟩ := location prog s.strictOrigins passedMutable_stable e s s rfl
    have loc : (locOf prog e).run s = .ok (r,s) := hr
    have finish : ∃ us, (do
        let found ← locOf prog e
        let some (o :: os, _) := found | return ls
        let ss ← (o :: os).mapM (placeShape prog)
        pure (PassedLoc.asView {conv := p.conv, place := o, places := o :: os, shapes := ss}
          p (← get).vars found :: ls) : CheckM _).run s = .ok (us,s) ∧ Quiet us := by
      rw [runOk loc]
      rcases r with _ | ⟨_ | ⟨o,os⟩,m⟩
      · exact ⟨_,rfl,hq⟩
      · exact ⟨_,rfl,hq⟩
      · obtain ⟨_,hs⟩ := shapes prog s (o :: os)
        rw [runOk hs]
        exact ⟨_,rfl,quietView hp _ _ _ hq⟩
    cases e with
    | transfer | withDrops => contradiction
    | place q =>
      have part : throughPart s.vars q = false := by
        simp only [simple, ns.correct, same] at he
        unfold throughPart
        cases f : s.vars.find? (·.name == (splitPlace q).1) with
        | none => rfl
        | some v =>
          rcases v with ⟨_,_,a,_,_,_,_,_⟩
          cases a <;> first | rfl | simp [f] at he
      have passed : ∃ l, (passedPlace prog p.conv q).run s = .ok (l,s) := by
        obtain ⟨_,hs⟩ := shapes prog s (resolvePlace s.vars q)
        simp only [passedPlace, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get,
          StateT.get, pure, Except.pure, Except.bind, part, Bool.false_eq_true, ↓reduceIte] at hs ⊢
        rw [hs]
        exact ⟨_,rfl⟩
      obtain ⟨_,passed⟩ := passed
      obtain ⟨b,elem,_⟩ := element prog q s s rfl
      have nv : takesView p = false := by simpa using view
      simp only [nv, Bool.false_eq_true, ↓reduceIte, pure_bind]
      split
      · exact ⟨_,rfl,hq⟩
      · rw [runOk elem]
        split
        · exact ⟨_,rfl,hq⟩
        · rw [runOk passed]
          exact ⟨_,rfl,quietView hp _ _ _ hq⟩
    | _ =>
      try dsimp only
      split
      · exact ⟨_,rfl,hq⟩
      · exact finish

/-- Prepare the exclusivity action now and perform it in the ordinary error
order. Shared origin failures and every unsupported argument keep the full check. -/
def conflicts (ns : Names) (f : Name) (ps : List Param) (es : List Expr)
    (shared rest : CheckM (List PassedLoc)) : CheckM (CheckM Unit) := do
  let extra ← shared
  if extra.isEmpty && quietArgs ns ps es && @decide _ (compareVars ns.vars (← get).vars) then
    return pure ()
  pure (checkExclusive (callLocations f ps (extra ++ (← rest))))

theorem conflicts_eq (ns : Names) (prog : Program) (f : Name) (ps : List Param) (es : List Expr)
    (shared : CheckM (List PassedLoc)) :
    conflicts ns f ps es shared (locationArgs prog ps es) = (do
      pure (checkExclusive (callLocations f ps ((← shared) ++ (← locationArgs prog ps es))))) := by
  unfold conflicts
  apply congrArg (shared >>= ·)
  funext extra s
  change (if extra.isEmpty && quietArgs ns ps es && @decide _ (compareVars ns.vars s.vars)
    then pure (pure ()) else (do pure (checkExclusive (callLocations f ps (extra ++ (← locationArgs prog ps es))))) : CheckM (CheckM Unit)) s = _
  split
  · rename_i h
    obtain ⟨h,same⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨empty,h⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨ls,hl,hq⟩ := quietArgs_ok prog ns s (of_decide_eq_true same) ps es h
    rw [List.isEmpty_iff.mp empty]
    unfold StateT.run at hl
    simp only [bind, StateT.bind, hl, Except.bind, List.nil_append,
      exclusive _ (quietCall ls hq f ps)]
  · rfl

end MojoGrimoire.Check.Probe
