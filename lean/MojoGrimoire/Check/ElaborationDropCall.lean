import MojoGrimoire.Check.ElaborationDropCallOrder

/-!
The body of the step of `TypeCleanup.DropBelow` for a call, up to the
check that ends it. A call's check types its arguments first
(`typeFirst`), requires the receiver of an in-place method to change
(`requireInPlace`), rejects a call of a variable (`rejectCalledVar`), and,
when its callee has a signature, finds the locations its arguments pass
(`locationArgs`), checks them in order (`callOrder`) and ends with
`finishCall`. Each of these tracks its source at a wrapping of
the arguments, so the check of a call with its arguments wrapped tracks the
source check whenever its `finishCall` does (`call_body`). When the callee
has no signature, the check fails at the source and at the wrapping alike,
but for a call of `len` with one argument, which has a step of its own.

`finishCall` is a premise of the step, given what is known when it runs:
the source check of the arguments, from the state the call started in,
and the places they are read from, erased alike (`Located`). It rechecks
and loads what the arguments read, and the releases around the call
follow it.
-/

namespace MojoGrimoire.Check.TypeCleanup

open MojoGrimoire.Core MojoGrimoire.Elab SlotPreservation ElaborationFrame RootCleanup CallInput
  StoragePreservation

/-- The error branch of the check of a call whose callee has no signature,
as `checkExprAs` runs it. -/
def callError (prog : Program) (f : Name) (args : List Expr) (err : CheckError) : CheckM Ty :=
  match f, args, err with
  | "len", [e], .unknownFunction _ => lenCall prog args (typeArgs prog args) (match e with
    | .place p => do checkIndices prog p; readPlace prog p
    | e@(.list t es) =>
      if emptyFirst e then rejectAfter (typeArgs prog es) (.noMatchingInit .unknown)
      else if t matches .array .. then lenLiteral prog es
      else checkExprAs prog false e
    | e => do checkExprAs prog (← locOf prog e).isSome e)
  | "len", _, .unknownFunction _ => lenCall prog args (typeArgs prog args) (pure .unknown)
  | _, _, .missingMethod .. => rejectAfter (typeArgs prog args) err
  | _, _, _ => throw err

/-- The fit of a call of `f`. -/
def callFit (prog : Program) (f : Name) : Fit := if (findStruct prog f).isSome then Fit.init (.struct f) else .call

/-- The check of a call of `f` after `typeFirst`, as `checkExprAs` runs
it. -/
def callRest (prog : Program) (asRef late : Bool) (f : Name) (args : List Expr) : CheckM Ty := do
  requireInPlace f args
  rejectCalledVar prog f (typeArgs prog args)
  match callSig prog f with
  | .ok sig =>
    let fit := callFit prog f
    let locs ← locationArgs prog sig.params args
    let ks ← callOrder (ownArgs prog args) (arityMisfit fit f sig.params.length args.length) locs
      (checkArgs prog fit f .call sig.params args sig.params.length args.length)
    finishCall prog asRef late f sig args ks
  | .error err => callError prog f args err

theorem call_place (prog : Program) (asRef late : Bool) (target : Option Place) (scalarArg : Bool) (f : Name)
    (q : Place) (rest : List Expr) :
    checkExprAs prog asRef (.call f (.place q :: rest)) late target scalarArg =
      (do typeFirst prog f (typePlace prog q) (typings prog rest); callRest prog asRef late f (.place q :: rest)) := by
  rw [checkExprAs.eq_7,typings_attach]
  rfl

theorem call_other (prog : Program) (asRef late : Bool) (target : Option Place) (scalarArg : Bool) (f : Name)
    {args : List Expr} (np : ∀ q rest, args ≠ .place q :: rest) :
    checkExprAs prog asRef (.call f args) late target scalarArg = callRest prog asRef late f args := by
  rw [checkExprAs.eq_8 _ _ _ _ _ _ _ np]
  rfl

theorem callError_fails (prog : Program) (f : Name) {args : List Expr} (notLen : ∀ e, f = "len" → args ≠ [e])
    (err : CheckError) (s : State) : ∃ e, (callError prog f args err).run s = .error e := by
  unfold callError
  split
  · rename_i e _; exact (notLen e rfl rfl).elim
  · unfold lenCall
    split
    · rename_i none; exact (none _ rfl).elim
    · exact rejectAfter_fails _ _ s
  · exact rejectAfter_fails _ _ s
  · exact ⟨err,rfl⟩

theorem requireInPlace_keeps (f : Name) (args : List Expr) : ReadOnly (requireInPlace f args) := by
  unfold requireInPlace
  split
  · exact readonly_mutable _ _
  · exact Preserves.pure _

theorem WrapsList.notLen {args args' : List Expr} (ws : WrapsList args args') {f : Name}
    (notLen : ∀ e, f = "len" → args ≠ [e]) : ∀ e, f = "len" → args' ≠ [e] := by
  intro e' isLen eq
  subst eq
  cases ws with
  | cons w rest => cases rest with | nil => exact notLen _ isLen rfl

/-- The premise of the call step for `finishCall`: from the states and
places that the check of the arguments gives, `finishCall` at the source
is tracked by `finishCall` at the wrapping. The check of the source's
arguments, from the call's start state `s`, is given. -/
def FinishTracks (p : Program) (asRef late late' : Bool) (f : Name) (args args' : List Expr) (s lowered : State) :
    Prop :=
  ∀ sig ks ks' mid out, callSig p f = .ok sig → Located ks ks' → Start p mid out (releasesList args') →
    Frame lowered out →
    (checkArgs p (callFit p f) f .call sig.params args sig.params.length args.length).run s = .ok (ks,mid) →
    Tracks Eq (finishCall p asRef late f sig args ks) (finishCall p asRef late' f sig args' ks') mid out

/-- The check of a call after `typeFirst` tracks its source at a wrapping of
the arguments, given the tracking of `finishCall`, from the states and
with the places the arguments' checks give. -/
theorem tracks_callRest (p : Program) (asRef late late' : Bool) (f : Name) {args args' : List Expr}
    (ws : WrapsList args args') {s lowered : State} (st : Start p s lowered (releasesList args'))
    (h : DropBelow p (5 * sizeOf (Expr.call f args)))
    (notLen : ∀ err e, callSig p f = .error err → f = "len" → args ≠ [e])
    (finish : FinishTracks p asRef late late' f args args' s lowered) :
    Tracks Eq (callRest p asRef late f args) (callRest p asRef late' f args') s lowered := by
  unfold callRest
  refine (tracks_requireInPlace f ws st.same).bind fun _ _ m1 o1 _ s1 f1 r1 => ?_
  have k1 : m1 = s := requireInPlace_keeps f args _ _ _ r1
  subst k1
  refine (tracks_rejectCalledVar p f _ _ s1).bind fun _ _ m2 o2 _ s2 f2 r2 => ?_
  have k2 : m2 = m1 := reject_called_state p f _ _ _ _ r2
  subst k2
  cases hs : callSig p f with
  | error err =>
    have noLen : ∀ e, f = "len" → args ≠ [e] := fun e isLen => notLen err e hs isLen
    refine ⟨fun a mid run => ?_,fun _ _ => callError_fails p f (ws.notLen noLen) err o2⟩
    obtain ⟨e,bad⟩ := callError_fails p f noLen err m2
    dsimp only at run
    rw [bad] at run; cases run
  | ok sig =>
    dsimp only
    have rl := locationArgs_wraps s2 p sig.params ws
    obtain ⟨a,_,ra,_,_⟩ := id rl
    refine (Relates.tracks s2 rl).bind fun locs locs' m3 o3 hl s3 f3 r3 => ?_
    rw [ra] at r3
    cases r3
    rw [ws.length]
    refine (tracks_callOrder _ _ _ hl (h.checkArgs (callFit p f) f .call sig.params args args' sig.params.length
      args.length m2 o3 (by drop_bound) ws (st.next s3 (f1.trans (f2.trans f3)) fun _ m => m))).bind
        fun ks ks' m4 o4 hk s4 f4 r4 => ?_
    exact finish sig ks ks' m4 o4 hs hk (st.next s4 (f1.trans (f2.trans (f3.trans f4))) fun _ m => m)
      (f1.trans (f2.trans (f3.trans f4))) (order_ok _ _ _ _ _ _ _ r4)

/-- The check of a call tracks its source at a wrapping of its arguments,
unless it is a call of `len` with one argument and no signature, given the
premise of `typeFirst` for a subscript of a struct and the tracking of
`finishCall`. -/
theorem call_body (p : Program) (asRef late late' : Bool) (target target' : Option Place)
    (scalarArg scalarArg' : Bool) (f : Name) {args args' : List Expr} (ws : WrapsList args args')
    {s lowered : State} (st : Start p s lowered (releasesList args')) (h : DropBelow p (5 * sizeOf (Expr.call f args)))
    (notLen : ∀ err e, callSig p f = .error err → f = "len" → args ≠ [e])
    (first : ∀ q rest q' rest', args = .place q :: rest → args' = .place q' :: rest' →
      ∀ x sig, inPlaceCallee f = false → calleeMethod f = some (x,"__getitem__",false) →
      callSig p f = .ok sig → FirstClass p (sig.params.drop 1) rest rest' s lowered)
    (finish : FinishTracks p asRef late late' f args args' s lowered) :
    Tracks Eq (checkExprAs p asRef (.call f args) late target scalarArg)
      (checkExprAs p asRef (.call f args') late' target' scalarArg') s lowered := by
  by_cases pl : ∃ q rest, args = .place q :: rest
  · obtain ⟨q,rest,rfl⟩ := pl
    cases ws with
    | cons w ws =>
      rename_i a' rest'
      cases w with
      | place wq =>
        rename_i q'
        rw [call_place,call_place]
        have recv : Start p s lowered (releasesPlace q') := st.sub fun _ m => by
          simp only [releasesList,releasesIn,List.mem_append]; exact .inl m
        have others : Start p s lowered (releasesList rest') := st.sub fun _ m => by
          simp only [releasesList,List.mem_append]; exact .inr m
        refine (typeFirst_step p f st.same (fun _ => tracks_inTypePhase st.same
          (h.typePlace q q' _ _ (by drop_bound) wq recv.typePhase))
          (fun sig _ => tracks_inTypePhase st.same (tracks_firstLoop p h _ ws (by drop_bound) others.typePhase))
          (first q rest q' rest' rfl rfl)).bind fun _ _ m o _ sm fr r => ?_
        have k : m = s := type_first_state p f _ _ _ _ _ r
        subst k
        exact tracks_callRest p asRef late late' f (.cons (.place wq) ws) (st.next sm fr fun _ m => m) h notLen
          fun sig ks ks' mid out hs hk st' later run => finish sig ks ks' mid out hs hk st' (fr.trans later) run
  · have np : ∀ q rest, args ≠ .place q :: rest := fun q rest eq => pl ⟨q,rest,eq⟩
    have np' : ∀ q rest, args' ≠ .place q :: rest := by
      intro q rest eq
      subst eq
      cases ws with
      | cons w _ => exact w.notPlace (fun q' eq => np q' _ (by rw [eq])) q rfl
    rw [call_other _ _ _ _ _ _ np,call_other _ _ _ _ _ _ np']
    exact tracks_callRest p asRef late late' f ws st h notLen finish

end MojoGrimoire.Check.TypeCleanup
