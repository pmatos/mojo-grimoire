import MojoGrimoireProofs.Check.ElaborationCallBorrow

/-!
Whole named operands in the pre- and post-call partitions. A place
passed by reference cannot be released before entry, including when a
second operand passes the very same place by value.
-/

namespace MojoGrimoire.Check.CallLive

open MojoGrimoire.Core MojoGrimoire.Elab SlotPreservation ElaborationFrame RootCleanup CallBorrow

theorem op_args (ctx : Ctx) (xs : List Name) (after held : List Place) :
    (elabOps ctx (places xs) after held).out = places xs ∧ (elabOps ctx (places xs) after held).dropped = [] := by
  induction xs generalizing after held with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    simp [places,elabOps,lateValue,isGetter,wrapLiteral,elabExpr,elabPlace,droppedIn,placeDrops,
      literalReads,MojoGrimoire.Check.union, List.filter_nil, List.nil_append, List.append_nil]
    exact ih after held

/-- A direct slot can occur at most once in the combined pre- and post-call schedule. -/
theorem distinct_drops (owned : List Place) (ds : List (List Place × Bool)) (after : List Place)
    (names : owned.Nodup) (each : ∀ d ∈ ds, d.1.Nodup) :
    ((opDrops owned ds after).1 ++ (opDrops owned ds after).2.1).Nodup := by
  let refs := (ds.filter (!·.2)).foldl (fun acc d => union acc d.1) []
  let vals := (ds.filter (·.2)).foldl (fun acc d => union acc d.1) []
  have unique : vals.Nodup := distinct_collect _ _ (by simp) (fun d mem => each d (List.mem_filter.mp mem).1)
  apply List.nodup_append.mpr
  refine ⟨(unique.filter (fun x => owned.contains x && !(union after refs).contains x)).filter _,
    (names.filter (fun x => refs.contains x && !after.contains x)).filter _, ?_⟩
  intro x first y last same
  subst y
  have pre := (List.mem_filter.mp (mem_of_mem_outerOnly first)).2
  have post := (List.mem_filter.mp (mem_of_mem_outerOnly last)).2
  change (_ && !(union after refs).contains x) = true at pre
  change (refs.contains x && _) = true at post
  have borrowed : x ∈ refs := by simpa using (Bool.and_eq_true_iff.mp post).1
  have kept := (mem_union x after refs).mpr (.inr borrowed)
  simp [kept] at pre

/-- Every selected root comes from a named input, is owned, and is dead after the call. -/
theorem selected_root (ctx : Ctx) (xs : List Name) (modes : List Bool) (after : List Place) (q : Place)
    (normal : ∀ x ∈ xs, ctx.sl.of (.var x) = [.var x]) :
    let ds := directArgs ctx (places xs) modes
    let d := opDrops ctx.owned ds after
    q ∈ d.1 ++ d.2.1 → ∃ x ∈ xs, q = .var x ∧ q ∈ ctx.owned ∧ q ∉ after := by
  intro ds d chosen
  let refs := (ds.filter (!·.2)).foldl (fun acc d => union acc d.1) []
  let vals := (ds.filter (·.2)).foldl (fun acc d => union acc d.1) []
  have traced (entries : List (List Place × Bool)) (part : ∀ e ∈ entries, e ∈ ds)
      (hit : q ∈ entries.foldl (fun acc d => union acc d.1) []) : ∃ x ∈ xs, q = .var x := by
    obtain empty | ⟨e,mem,pos⟩ := (mem_collect q entries []).mp hit
    · contradiction
    · obtain ⟨x,yes,eq⟩ := inputs ctx xs modes normal e (part e mem)
      exact ⟨x,yes,List.mem_singleton.mp (eq ▸ pos)⟩
  rcases List.mem_append.mp chosen with pre | post
  · have sel := (List.mem_filter.mp (mem_of_mem_outerOnly pre))
    change q ∈ vals ∧ (ctx.owned.contains q && !(union after refs).contains q) = true at sel
    obtain ⟨x,member,eq⟩ := traced _ (fun _ m => (List.mem_filter.mp m).1) sel.1
    have own := (Bool.and_eq_true_iff.mp sel.2).1
    have notKept := (Bool.and_eq_true_iff.mp sel.2).2
    exact ⟨x,member,eq,by simpa using own,fun later => by simp [(mem_union q after refs).mpr (.inl later)] at notKept⟩
  · have sel := (List.mem_filter.mp (mem_of_mem_outerOnly post))
    change q ∈ ctx.owned ∧ (refs.contains q && !after.contains q) = true at sel
    obtain ⟨byRef,late⟩ := Bool.and_eq_true_iff.mp sel.2
    obtain ⟨x,member,eq⟩ := traced _ (fun _ m => (List.mem_filter.mp m).1) (by simpa using byRef : q ∈ refs)
    exact ⟨x,member,eq,sel.1,by simpa using late⟩

theorem call_available (ctx : Ctx) (args : List Name) (modes : List Bool) (after : List Place) (mid : State)
    (normal : ∀ x ∈ args, ctx.sl.of (.var x) = [.var x]) (unique : ctx.owned.Nodup)
    (dying : ∀ x ∈ args, .var x ∈ ctx.owned → .var x ∉ after → Ready (.var x) mid) :
    let d := opDrops ctx.owned (directArgs ctx (places args) modes) after
    Available (d.1 ++ d.2.1) mid := by
  let direct := directArgs ctx (places args) modes
  have uniqueInputs (d) (used : d ∈ direct) : d.1.Nodup := by
    obtain ⟨x,_,eq⟩ := inputs ctx args modes normal d used
    simp [eq]
  refine ⟨distinct_drops ctx.owned direct after unique uniqueInputs,?_⟩
  intro q selected
  obtain ⟨x,inArgs,rfl,own,gone⟩ := selected_root ctx args modes after q normal selected
  exact dying x inArgs own gone

end MojoGrimoire.Check.CallLive
