import MojoGrimoire.Check.ElaborationDropCopy

/-!
The pieces of the check of a subscript's index (`checkIndex`) that the
step of `TypeCleanup.DropBelow` for it needs. The check runs inside
`inIndex`, which sets and restores one flag of the state, so it is tracked
when its body is. An index of a list or an array that is no place, list
literal or string is checked by `resultCopyLast`, whose handler always
fails again, so it is tracked when the index's check is. A second wrapper
around an index (`WrapsInner.after`) releases its places once the index
is checked: an empty inner wrapper checks as the operation it wraps, a
binary operation included (`inner_empty`), and the releases keep the shape
(`tracks_released`).
-/

namespace MojoGrimoire.Check.TypeCleanup

open MojoGrimoire.Core MojoGrimoire.Elab SlotPreservation ElaborationFrame RootCleanup CallInput
  StoragePreservation

/-- The state in which `inIndex` runs its check. -/
def indexStateOf (s : State) : State := {s with strictOrigins := s.strictIndices}

theorem inIndex_run {α : Type} (x : CheckM α) (s : State) :
    (inIndex x).run s = (x.run (indexStateOf s)).bind
      (fun pair => .ok (pair.1,{pair.2 with strictOrigins := s.strictOrigins})) := by
  change (x.run (indexStateOf s)).bind _ = _
  cases x.run (indexStateOf s) <;> rfl

theorem Start.index {p : Program} {s lowered : State} {rs : List Place} (st : Start p s lowered rs) :
    Start p (indexStateOf s) (indexStateOf lowered) rs := by
  refine ⟨⟨st.same.1,?_⟩,st.quiet,st.phase,fun q m => (st.legal q m).extends fun _ v seen => ⟨v,seen,rfl,rfl⟩⟩
  simp only [indexStateOf]; rw [st.same.2]

theorem tracks_inIndex {α β : Type} {R : α → β → Prop} {x : CheckM α} {x' : CheckM β} {s lowered : State}
    (same : Same s lowered) (h : Tracks R x x' (indexStateOf s) (indexStateOf lowered)) :
    Tracks R (inIndex x) (inIndex x') s lowered := by
  have so : lowered.strictOrigins = s.strictOrigins := by rw [same.2]
  refine ⟨fun a mid run => ?_,fun e run => ?_⟩
  · rw [inIndex_run] at run
    cases hx : x.run (indexStateOf s) with
    | error e => rw [hx] at run; cases run
    | ok pair =>
      rw [hx] at run; cases run
      obtain ⟨b,out,r,sm,fr,low⟩ := h.1 pair.1 pair.2 hx
      refine ⟨b,{out with strictOrigins := lowered.strictOrigins},r,⟨sm.1,?_⟩,fr,?_⟩
      · rw [sm.2,so]
      · rw [inIndex_run,low]; rfl
  · rw [inIndex_run] at run
    cases hx : x.run (indexStateOf s) with
    | error e0 =>
      obtain ⟨e',low⟩ := h.2 e0 hx
      exact ⟨e',by rw [inIndex_run,low]; rfl⟩
    | ok pair => rw [hx] at run; cases run

theorem tracks_expect {s lowered : State} (same : Same s lowered) (a b : Ty) :
    Tracks Eq (expect a b) (expect a b) s lowered := by
  unfold expect
  exact Tracks.ite _ (fun _ => Tracks.pure same rfl) (fun _ => tracks_throw _ _)

theorem tracks_expectArg {s lowered : State} (same : Same s lowered) (fit : Fit) (a b : Ty) :
    Tracks Eq (expectArg fit a b) (expectArg fit a b) s lowered := by
  unfold expectArg
  exact Tracks.ite _ (fun _ => Tracks.pure same rfl) (fun _ => tracks_throw _ _)

theorem copyLast_ok (e : Expr) (fit : Fit) (t : Ty) (check : Bool → CheckM Ty) (retry : CheckM Bool) {s mid : State}
    {t0 : Ty} (h : (check false).run s = .ok (t0,mid)) :
    (resultCopyLast e fit t check retry).run s = (expectArg fit t t0).run mid := by
  unfold resultCopyLast
  rw [bind_value (catch_ok h)]

/-- `resultCopyLast` fails whenever the check as a value fails: its handler
throws again. -/
theorem copyLast_fails (e : Expr) (fit : Fit) (t : Ty) (check : Bool → CheckM Ty) (retry : CheckM Bool) {s : State}
    {e0 : CheckError} (h : (check false).run s = .error e0) :
    ∃ e', (resultCopyLast e fit t check retry).run s = .error e' := by
  cases hr : (resultCopyLast e fit t check retry).run s with
  | error e' => exact ⟨e',rfl⟩
  | ok pair =>
    exfalso
    unfold resultCopyLast at hr
    obtain ⟨v,u,handled,_⟩ := bind_success hr
    rw [try_fails _ _ _ _ h] at handled
    dsimp only at handled
    repeat' (first | (cases handled; done) | (obtain ⟨_,_,_,handled⟩ := bind_success handled) | split at handled)

theorem tracks_resultCopyLast {e e' : Expr} (fit : Fit) (t : Ty) {check check' : Bool → CheckM Ty}
    (retry retry' : CheckM Bool) {s lowered : State} (h : Tracks Eq (check false) (check' false) s lowered) :
    Tracks Eq (resultCopyLast e fit t check retry) (resultCopyLast e' fit t check' retry') s lowered := by
  refine ⟨fun a mid run => ?_,fun err run => ?_⟩
  · cases hc : (check false).run s with
    | error e0 =>
      obtain ⟨_,thrown⟩ := copyLast_fails e fit t check retry hc
      rw [thrown] at run; cases run
    | ok pair =>
      rw [copyLast_ok e fit t check retry hc] at run
      obtain ⟨b,out,eq,same,frame,low⟩ := h.1 pair.1 pair.2 hc
      subst eq
      obtain ⟨_,out',_,same',frame',low'⟩ := (tracks_expectArg same fit t pair.1).1 a mid run
      exact ⟨(),out',rfl,same',frame.trans frame',by rw [copyLast_ok e' fit t check' retry' low]; exact low'⟩
  · cases hc : (check false).run s with
    | error e0 =>
      obtain ⟨e1,low⟩ := h.2 e0 hc
      exact copyLast_fails e' fit t check' retry' low
    | ok pair =>
      rw [copyLast_ok e fit t check retry hc] at run
      obtain ⟨b,out,eq,same,_,low⟩ := h.1 pair.1 pair.2 hc
      subst eq
      obtain ⟨e1,low'⟩ := (tracks_expectArg same fit t pair.1).2 err run
      exact ⟨e1,by rw [copyLast_ok e' fit t check' retry' low]; exact low'⟩

theorem cleanup_empty (p : Program) (e : Expr) (target : Option Place) (inner : Bool → CheckM Ty) :
    checkCleanup p e false target [] [] inner = inner false := by
  simp [checkCleanup,checkPreCall,endDrops]

/-- An empty wrapper checks as the operation it wraps, a binary operation
included. -/
theorem inner_empty (p : Program) (asRef : Bool) (e : Expr) :
    checkExprAs p asRef (.withDrops e [] [] []) false none false = checkExprAs p asRef e false none false := by
  by_cases bin : ∃ op a b, e = .binary op a b
  · obtain ⟨op,a,b,rfl⟩ := bin
    by_cases lit : ∃ t es, a = .list t es
    · obtain ⟨t,es,rfl⟩ := lit
      rw [checkExprAs.eq_13,checkExprAs.eq_11]; rfl
    · have lit' : ∀ t es, a ≠ .list t es := fun t es eq => lit ⟨t,es,eq⟩
      rw [checkExprAs.eq_14 _ _ _ _ _ _ _ _ _ _ _ (fun t es _ eq _ => lit' t es eq),
        checkExprAs.eq_12 _ _ _ _ _ _ _ _ (fun t es _ eq _ => lit' t es eq)]
      rfl
  · rw [checkExprAs.eq_22 _ _ _ _ _ _ _ _ _ (fun op a b eq => bin ⟨op,a,b,eq⟩),List.nil_append,cleanup_empty]

/-- The check of an index in a second wrapper: the index, then its
releases. -/
theorem released_eq (p : Program) (asRef : Bool) (e : Expr) (due : List Place) :
    checkExprAs p asRef (.withDrops (.withDrops e [] [] []) [] [] due) false none false =
      (do let t ← checkExprAs p asRef e false none false; endDrops p due t) := by
  rw [checkExprAs.eq_22 _ _ _ _ _ _ _ _ _ (fun _ _ _ eq => by cases eq),
    cleanup_plain p _ false none [] ([] ++ due) _ rfl,inner_empty]
  simp [checkPreCall]

/-- Releases after a check with an empty inner wrapper, as the second
wrapper of an index puts them, keep the shape when they are destructible. -/
theorem tracks_released (p : Program) (asRef : Bool) {act : CheckM Ty} (e : Expr) (due : List Place)
    {s lowered : State} (st : Start p s lowered due)
    (inner : Tracks Eq act (checkExprAs p asRef e false none false) s lowered) :
    Tracks Eq act (checkExprAs p asRef (.withDrops (.withDrops e [] [] []) [] [] due) false none false) s lowered := by
  rw [released_eq]
  refine ⟨fun t mid run => ?_,fun err run => ?_⟩
  · obtain ⟨t',out,eqt,same,frame,low⟩ := inner.1 t mid run
    subst eqt
    obtain ⟨out1,same1,ran1⟩ := end_target p out due t none (frame.silent st.quiet) (frame.phase st.phase)
      (.inl fun q m => (st.legal q m).extends frame.extends)
    exact ⟨t,out1,rfl,same.trans same1,frame.trans same1.frame,by rw [bind_value low]; exact ran1⟩
  · obtain ⟨e',low⟩ := inner.2 err run
    exact ⟨e',by rw [StateT.run_bind,low]; rfl⟩

end MojoGrimoire.Check.TypeCleanup
