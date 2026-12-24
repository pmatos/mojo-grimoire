import MojoGrimoire.Check.Expr

/-!
A location probe reads the variables in scope and the strictness of
origin checking, and never changes the state. Store its result while
the surrounding call is checked. A change to either input falls back to
the probe, as does a different state when reuse is not possible (#305).
-/
namespace MojoGrimoire.Check.Probe

open MojoGrimoire.Core

def Stable {α : Type} (x : CheckM α) : Prop :=
  ∀ s t : State, s.vars = t.vars → ∃ a, x.run s = .ok (a,s) ∧ x.run t = .ok (a,t)

theorem Stable.ret {α : Type} (a : α) : Stable (pure a) := fun _ _ _ => ⟨_, rfl, rfl⟩

theorem Stable.bind {α β : Type} {x : CheckM α} {k : α → CheckM β}
    (h : Stable x) (g : ∀ a, Stable (k a)) : Stable (x >>= k) := by
  intro s t same
  obtain ⟨a,hs,ht⟩ := h s t same
  obtain ⟨b,ks,kt⟩ := g a s t same
  exact ⟨b, by rw [StateT.run_bind,hs]; exact ks, by rw [StateT.run_bind,ht]; exact kt⟩

theorem Stable.read {α : Type} (k : List VarState → CheckM α) (h : ∀ v, Stable (k v)) :
    Stable (do k (← get).vars) := by
  intro s t same
  change ∃ a, (k s.vars).run s = .ok (a,s) ∧ (k t.vars).run t = .ok (a,t)
  rw [same]
  exact h _ _ _ same

theorem find (f : Name) : Stable (findVar f) :=
  Stable.read (fun v => pure (v.find? (fun w : VarState => w.name == f))) fun _ => .ret _

theorem place (p : Program) (q : Place) (s t : State) (same : s.vars = t.vars) :
    (∃ ty, (placeTy p q).run s = .ok (ty,s) ∧ (placeTy p q).run t = .ok (ty,t)) ∨
    (∃ err, (placeTy p q).run s = .error err ∧ (placeTy p q).run t = .error err) := by
  match q with
  | .var x | .deref x _ =>
    obtain ⟨v,hs,ht⟩ := find x s t same
    simp only [placeTy, lookup, StateT.run_bind, hs, ht]
    cases v
    · exact .inr ⟨_,rfl,rfl⟩
    · exact .inl ⟨_,rfl,rfl⟩
  | .transferred u => rw [placeTy]; exact place p u s t same
  | .field u f =>
    have member :
        ((rejectLackedMember p u f).run s = .ok ((), s) ∧
          (rejectLackedMember p u f).run t = .ok ((), t)) ∨
        (∃ err, (rejectLackedMember p u f).run s = .error err ∧
          (rejectLackedMember p u f).run t = .error err) := by
      rw [rejectLackedMember_run, rejectLackedMember_run, same]
      cases u with
      | var x =>
        simp only
        split
        · exact .inr ⟨_,rfl,rfl⟩
        · exact .inl ⟨rfl,rfl⟩
      | _ => exact .inl ⟨rfl,rfl⟩
    rw [placeTy]
    rcases member with ⟨ms,mt⟩ | ⟨err,ms,mt⟩
    · simp only [StateT.run_bind, ms, mt]
      dsimp only [bind, Except.bind]
      rcases place p u s t same with ⟨ty,hs,ht⟩ | ⟨err,hs,ht⟩
      · rw [hs,ht]
        dsimp only
        cases memberTy p f ty
        · exact .inr ⟨_,rfl,rfl⟩
        · exact .inl ⟨_,rfl,rfl⟩
      · rw [hs,ht]; exact .inr ⟨_,rfl,rfl⟩
    · rw [StateT.run_bind,StateT.run_bind,ms,mt]; exact .inr ⟨_,rfl,rfl⟩
  | .index u _ =>
    rw [placeTy]
    rcases place p u s t same with ⟨ty,hs,ht⟩ | ⟨err,hs,ht⟩
    · simp only [StateT.run_bind,hs,ht]
      dsimp only [bind,Except.bind]
      cases elementOf p ty
      · exact .inr ⟨_,rfl,rfl⟩
      · exact .inl ⟨_,rfl,rfl⟩
    · rw [StateT.run_bind,StateT.run_bind,hs,ht]; exact .inr ⟨_,rfl,rfl⟩

theorem probe {α : Type} (p : Program) (q : Place) (f : Ty → Option α) :
    Stable (tryCatch (do pure (f (← placeTy p q))) fun _ => pure none) := by
  intro s t same
  change ∃ a, tryCatch ((placeTy p q >>= fun u => pure (f u)).run s) _ = .ok (a,s) ∧
    tryCatch ((placeTy p q >>= fun u => pure (f u)).run t) _ = .ok (a,t)
  rcases place p q s t same with ⟨ty,hs,ht⟩ | ⟨err,hs,ht⟩ <;>
    simp only [StateT.run_bind,hs,ht] <;> exact ⟨_,rfl,rfl⟩

theorem element (p : Program) (q : Place) : Stable (intElemBool p q) := by
  unfold intElemBool
  have h : Stable (intElem p q) := by
    cases q <;> unfold intElem <;> first | exact .ret _ | exact probe p _ (fun t => some (computedElement t))
  exact h.bind fun _ => .ret _

theorem self_stable (p : Program) (os : List OriginPart) (self : Option Param) (q : Place) :
    Stable (openedSelf p os self q) :=
  Stable.read (fun v => pure ((self.map fun s => openedPlaces p os s (.place q) v).getD ([], true))) fun _ => .ret _

mutual
theorem location (p : Program) (strict : Bool) {m : Place → CheckM Bool}
    (hm : ∀ q, Stable (m q)) : (e : Expr) → Stable (locOfAs p strict e m)
  | .place q => by
    unfold locOfAs
    exact Stable.read (fun v => do pure (some (resolvePlace v q, ← m q)))
      fun _ => (hm _).bind fun _ => .ret _
  | .call f args => by
    unfold locOfAs
    refine (find f).bind fun v => ?_
    split
    · exact .ret _
    · split
      · exact argsStable p strict hm _ _ _
      · exact .ret _
  | .method q n args => by
    unfold locOfAs
    refine Stable.bind (probe p q (pointeesOf n)) fun named => ?_
    split
    · exact .ret _
    refine Stable.bind (probe p q fun t =>
      (methodSig p t n args.length).toOption.map (·, referent t q)) fun called => ?_
    split
    · rename_i self params result os _ target
      refine (argsStable p strict hm os params args).bind fun r => ?_
      split
      · rename_i given mr
        refine (self_stable p os self q).bind fun opened => ?_
        dsimp only
        generalize opened.1 ++ given = rest, (mr && opened.2) = mr
        split
        · rename_i recv
          split
          · let resolve := if result matches .listIter .. then iteratorOrigins else resolvePlace
            exact Stable.read (fun v => do pure (some (namedParts os recv.name (resolve v target) ++ rest, receiverPassesOn os recv (← m q) && mr)))
              fun _ => (hm _).bind fun _ => .ret _
          · exact .ret _
        · exact .ret _
      · exact .ret _
    · exact .ret _
  | .withDrops e _ _ _ => by unfold locOfAs; exact location p strict hm e
  | .int _ | .num _ | .bool _ | .str _ | .transfer _ | .copy _ | .unary .. | .binary ..
    | .list .. | .listInit .. | .temp .. | .funRef _ | .callValue .. => by unfold locOfAs; exact .ret _

theorem argsStable (p : Program) (strict : Bool) {m : Place → CheckM Bool}
    (hm : ∀ q, Stable (m q)) (os : List OriginPart) :
    (ps : List Param) → (es : List Expr) → Stable (originsOf p strict os ps es m)
  | prm :: prms, a :: args => by
    unfold originsOf
    refine (argsStable p strict hm os prms args).bind fun r => ?_
    split
    · rename_i rest b
      split
      · exact Stable.read (fun v => pure (some (match a with
          | .transfer q => namedParts os prm.name (resolvePlace v q) ++ rest | _ => rest, b))) fun _ => .ret _
      · split
        · split
          · refine (element p _).bind fun x => ?_
            split
            · exact .ret _
            · refine (location p strict hm a).bind fun _ => ?_
              split <;> exact .ret _
          · refine (location p strict hm a).bind fun _ => ?_
            split <;> exact .ret _
        · exact Stable.read (fun v => pure (some ((openedPlaces p os prm a v).1 ++ rest,
            b && (openedPlaces p os prm a v).2))) fun _ => .ret _
    · exact .ret _
  | [], _ => by unfold originsOf; exact .ret _
  | _ :: _, [] => by unfold originsOf; exact .ret _
end

local instance : DecidableEq Place := fun a b => decidable_of_iff _ (Place.beq_iff a b)
deriving instance DecidableEq for ShapeStep
deriving instance DecidableEq for Access
deriving instance DecidableEq for VarState
def compareVars (a b : List VarState) : Decidable (a = b) :=
  withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) a b (fun _ => inferInstance)

abbrev Result := Option (List Place × Bool)

/-- A saved probe, with the original operation for other scopes. Keeping
the result in a field computes it when the probe is made, before it is
asked for the first time by the enclosing call. -/
structure Snapshot where
  vars : List VarState
  strict : Bool
  value : Result
  fallback : Bool → CheckM Result

def memo (s : State) (x : Bool → CheckM Result) : Snapshot :=
  ⟨s.vars, s.strictOrigins, ((x s.strictOrigins).run s).toOption.bind Prod.fst, x⟩

def Snapshot.read (v : Snapshot) (b : Bool) : CheckM Result := fun t =>
  if b == v.strict && @decide _ (compareVars v.vars t.vars) then .ok (v.value,t)
  else (v.fallback b).run t

theorem memo_eq (s : State) (x : Bool → CheckM Result) (stable : ∀ b, Stable (x b)) :
    (memo s x).read = x := by
  funext b t
  unfold Snapshot.read memo
  split
  · next h =>
    dsimp only at h ⊢
    obtain ⟨hb,hv⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨r,hs,ht⟩ := stable b s t (of_decide_eq_true hv)
    rw [← eq_of_beq hb,hs]; exact ht.symm
  · rfl

theorem passedMutable_stable (q : Place) : Stable (passedMutable q) :=
  Stable.read (fun v => pure (canChangeIn v q && !throughTransfer q)) fun _ => .ret _

theorem memo_loc (s : State) (p : Program) (e : Expr) :
    (memo s (fun b => locOfAs p b e passedMutable)).read = fun b => locOfAs p b e passedMutable :=
  memo_eq _ _ fun b => location p b passedMutable_stable e

end MojoGrimoire.Check.Probe
