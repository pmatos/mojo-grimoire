import MojoGrimoire.Check.ElaborationWraps
import MojoGrimoire.Check.ElaborationHidden
import MojoGrimoire.Check.ElaborationTypePreCall
import MojoGrimoire.Check.ElaborationOperationCleanup

/-!
The frame of the second-pass induction of #38. The source check of an
expression runs in one state and the check of its wrapping (`Wraps`) in
another of the same shape (`Same`), quiet and outside instantiation, in
which every place that a wrapper releases is destructible (`Start`). A
check `act'` follows a check `act` (`Follows`) when whatever `act`
gives, `act'` gives too, related by `R`, in a state of the same shape
that keeps the bindings, the reachability, the phase and the setting of
every check of the state it started from (`Frame`). Each place of a
wrapping has the same form once the releases are erased (`stripPlace`), so
it has the same type and the same root.
-/

namespace MojoGrimoire.Check.TypeCleanup

open MojoGrimoire.Core MojoGrimoire.Elab SlotPreservation ElaborationFrame RootCleanup CallInput

theorem Same.symm {s out : State} (h : Same s out) : Same out s := by
  refine ⟨h.1.symm,?_⟩
  rw [h.2]

/-- `out` keeps the bindings of `s`, position by position, its
reachability, its phase and whether every check is on. -/
def Frame (s out : State) : Prop :=
  Aligned s.vars out.vars ∧ out.live = s.live ∧ out.phase = s.phase ∧ out.allChecks = s.allChecks

theorem Frame.refl (s : State) : Frame s s := ⟨Aligned.refl _,rfl,rfl,rfl⟩

theorem Frame.trans {s mid out : State} (h : Frame s mid) (more : Frame mid out) : Frame s out :=
  ⟨h.1.trans more.1,more.2.1.trans h.2.1,more.2.2.1.trans h.2.2.1,more.2.2.2.trans h.2.2.2⟩

theorem Same.frame {s out : State} (h : Same s out) : Frame s out := by
  refine ⟨h.1,?_,?_,?_⟩ <;> rw [h.2]

theorem Frame.silent {s out : State} (h : Frame s out) (quiet : Silent s) : Silent out := by
  rcases quiet with dead | ⟨phase,ordinary⟩
  · exact .inl (h.2.1.trans dead)
  · exact .inr ⟨h.2.2.1.trans phase,h.2.2.2.trans ordinary⟩

theorem Frame.phase {s out : State} (h : Frame s out) (phase : s.phase ≠ .inst) : out.phase ≠ .inst := by
  rw [h.2.2.1]; exact phase

theorem Frame.extends {s out : State} (h : Frame s out) : Extends s out :=
  fun x v seen => h.1.find x v seen

/-- Two states of the same shape stay of the same shape when each keeps
its own. -/
theorem Same.across {s lowered mid out : State} (same : Same s lowered) (src : Same s mid) (low : Same lowered out) :
    Same mid out :=
  src.symm.trans (same.trans low)

mutual
/-- The places that the wrappers in an expression release, those in the
indices of its places included. -/
def releasesIn : Expr → List Place
  | .withDrops e pre early post => pre ++ early ++ post ++ releasesIn e
  | .place p | .transfer p | .copy p => releasesPlace p
  | .call _ args | .list _ args | .listInit _ args => releasesList args
  | .method p _ args => releasesPlace p ++ releasesList args
  | .unary _ a | .temp _ a => releasesIn a
  | .binary _ a b => releasesIn a ++ releasesIn b
  | .int _ | .bool _ | .str _ => []

/-- The places that the wrappers in the indices of a place release. -/
def releasesPlace : Place → List Place
  | .var _ => []
  | .field p _ | .transferred p => releasesPlace p
  | .index p i => releasesPlace p ++ releasesIn i

/-- The places that the wrappers in a list of operands release. -/
def releasesList : List Expr → List Place
  | [] => []
  | e :: es => releasesIn e ++ releasesList es
end

theorem releases_withDropsOf (e : Expr) (pre early post : List Place) :
    releasesIn (withDropsOf e pre early post) = pre ++ early ++ post ++ releasesIn e := by
  unfold withDropsOf
  split
  · rename_i h
    simp only [Bool.and_eq_true,List.isEmpty_iff] at h
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := h
    rfl
  · rfl

/-- The explicit state `lowered` at which a check of a wrapping starts,
against the state `s` of the source check: the same shape, quiet, outside
instantiation, and every place in `rs` destructible. -/
structure Start (p : Program) (s lowered : State) (rs : List Place) : Prop where
  same : Same s lowered
  quiet : Silent lowered
  phase : lowered.phase ≠ .inst
  legal : ∀ q ∈ rs, Legal p lowered q

/-- A start moves to any later pair of states of the same shape that keep
the frame, for any of its releases. -/
theorem Start.next {p : Program} {s lowered mid out : State} {rs rs' : List Place} (h : Start p s lowered rs)
    (same : Same mid out) (frame : Frame lowered out) (sub : ∀ q ∈ rs', q ∈ rs) : Start p mid out rs' :=
  ⟨same,frame.silent h.quiet,frame.phase h.phase,fun q mem => (h.legal q (sub q mem)).extends frame.extends⟩

theorem Start.sub {p : Program} {s lowered : State} {rs rs' : List Place} (h : Start p s lowered rs)
    (sub : ∀ q ∈ rs', q ∈ rs) : Start p s lowered rs' :=
  h.next h.same (Frame.refl _) sub

/-- Whatever `act` gives from `s`, `act'` gives from `lowered`, related by
`R`, in a state of the same shape that keeps the frame of `lowered`. -/
def Follows {α β : Type} (R : α → β → Prop) (act : CheckM α) (act' : CheckM β) (s lowered : State) : Prop :=
  ∀ a mid, act.run s = .ok (a,mid) → ∃ b out, R a b ∧ Same mid out ∧ Frame lowered out ∧ act'.run lowered = .ok (b,out)

theorem Follows.bind {α α' β β' : Type} {R : α → α' → Prop} {S : β → β' → Prop} {act : CheckM α}
    {act' : CheckM α'} {k : α → CheckM β} {k' : α' → CheckM β'} {s lowered : State} (h : Follows R act act' s lowered)
    (next : ∀ a a' mid out, R a a' → Same mid out → Frame lowered out → act.run s = .ok (a,mid) →
      Follows S (k a) (k' a') mid out) :
    Follows S (act >>= k) (act' >>= k') s lowered := by
  intro b fin run
  obtain ⟨a,mid,ha,hk⟩ := bind_success run
  obtain ⟨a',out,r,same,frame,ha'⟩ := h a mid ha
  obtain ⟨b',fin',rb,same',frame',hk'⟩ := next a a' mid out r same frame ha b fin hk
  exact ⟨b',fin',rb,same',frame.trans frame',by rw [bind_value ha']; exact hk'⟩

theorem Follows.pure {α β : Type} {R : α → β → Prop} {a : α} {b : β} {s lowered : State} (same : Same s lowered)
    (r : R a b) : Follows R (Pure.pure a : CheckM α) (Pure.pure b : CheckM β) s lowered := by
  intro a' mid run
  cases run
  exact ⟨b,lowered,r,same,Frame.refl _,rfl⟩

/-- Two actions that each keep the shape of their own state, and give the
same value, follow each other. -/
theorem Follows.keeps {α : Type} {act act' : CheckM α} {s lowered : State} (same : Same s lowered)
    (each : ∀ a mid, act.run s = .ok (a,mid) → Same s mid ∧ ∃ out, Same lowered out ∧ act'.run lowered = .ok (a,out)) :
    Follows Eq act act' s lowered := by
  intro a mid run
  obtain ⟨src,out,low,ran⟩ := each a mid run
  exact ⟨a,out,rfl,same.across src low,low.frame,ran⟩

/-- Read-only actions that give the same value in the two states. -/
theorem Follows.reads {α : Type} {act act' : CheckM α} {s lowered : State} (same : Same s lowered)
    (each : ∀ a mid, act.run s = .ok (a,mid) → mid = s ∧ act'.run lowered = .ok (a,lowered)) :
    Follows Eq act act' s lowered :=
  Follows.keeps same fun a mid run => by
    obtain ⟨rfl,ran⟩ := each a mid run
    exact ⟨Same.refl _,lowered,Same.refl _,ran⟩

theorem Follows.discard {α β : Type} {R : α → β → Prop} {act : CheckM α} {act' : CheckM β} {s lowered : State}
    (h : Follows R act act' s lowered) :
    Follows Eq (do let _ ← act; Pure.pure ()) (do let _ ← act'; Pure.pure ()) s lowered :=
  h.bind fun _ _ _ _ _ same _ _ => Follows.pure same rfl

mutual
/-- A wrapping erases to the expression it wraps. -/
theorem Wraps.strip {e e' : Expr} : Wraps e e' → stripExpr e = stripExpr e'
  | .int _ | .bool _ | .str _ => rfl
  | .place w | .transfer w => by simp only [stripExpr,w.strip]
  | .copy (pre := pre) (early := early) (post := post) w => by
    unfold withDropsOf; split <;> simp only [stripExpr,w.strip]
  | .call (pre := pre) (early := early) (post := post) w => by
    unfold withDropsOf; split <;> simp only [stripExpr,w.strip]
  | .method (pre := pre) (early := early) (post := post) w ws => by
    unfold withDropsOf; split <;> simp only [stripExpr,w.strip,ws.strip]
  | .unary (pre := pre) (early := early) (post := post) w => by
    unfold withDropsOf; split <;> simp only [stripExpr,w.strip]
  | .arith (pre := pre) (early := early) (post := post) _ a b => by
    unfold withDropsOf; split <;> simp only [stripExpr,a.strip,b.strip]
  | .logic (pre := pre) (post := post) _ a b => by
    unfold withDropsOf; split <;> simp only [stripExpr,a.strip,b.strip]
  | .intList w => by simp only [stripExpr,w.strip]
  | .list (pre := pre) (early := early) (post := post) _ w => by
    unfold withDropsOf; split <;> simp only [stripExpr,w.strip]
  | .listInit (pre := pre) (early := early) (post := post) w => by
    unfold withDropsOf; split <;> simp only [stripExpr,w.strip]
  | .temp w => by simp only [stripExpr,w.strip]

theorem WrapsInner.strip {e e' : Expr} : WrapsInner e e' → stripExpr e = stripExpr e'
  | .plain w => w.strip
  | .after _ w => by simp only [stripExpr,w.strip]

theorem WrapsList.strip {es es' : List Expr} : WrapsList es es' → stripExprs es = stripExprs es'
  | .nil => rfl
  | .cons w ws => by simp only [stripExprs,w.strip,ws.strip]

theorem WrapsPlace.strip {p q : Place} : WrapsPlace p q → stripPlace p = stripPlace q
  | .var _ => rfl
  | .field _ w | .transferred w => by simp only [stripPlace,w.strip]
  | .index w i => by simp only [stripPlace,w.strip,i.strip]
end

end MojoGrimoire.Check.TypeCleanup
