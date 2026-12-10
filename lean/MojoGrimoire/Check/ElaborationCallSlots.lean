import MojoGrimoire.Check.ElaborationCallBorrow

/-!
Whole named operands in the pre- and post-call partitions. A place
passed by reference cannot be released before entry, including when a
second operand passes the very same place by value.
-/

namespace MojoGrimoire.Check.CallLive

open MojoGrimoire.Core MojoGrimoire.Elab SlotPreservation ElaborationFrame RootCleanup CallBorrow

local instance : LawfulBEq Place := {eq_of_beq := (Place.beq_iff _ _).mp, rfl := (Place.beq_iff _ _).mpr rfl}

theorem mem_union (q : Place) (as bs : List Place) : q ∈ union as bs ↔ q ∈ as ∨ q ∈ bs := by
  by_cases found : q ∈ as <;> simp [union,found]

theorem mem_collect (q : Place) (ds : List (List Place × Bool)) (acc : List Place) :
    q ∈ ds.foldl (fun found d => union found d.1) acc ↔ q ∈ acc ∨ ∃ d ∈ ds, q ∈ d.1 := by
  induction ds generalizing acc with
  | nil => simp
  | cons d ds ih => simp [ih,mem_union,or_assoc]

/-- All direct slots of a borrowed operand are protected until the callee starts. -/
theorem reserved (q : Place) (owned : List Place) (direct : List (List Place × Bool)) (after ps : List Place)
    (arg : (ps,false) ∈ direct) (borrowed : q ∈ ps) : q ∉ (opDrops owned direct after).1 := by
  let refs := (direct.filter (!·.2)).foldl (fun acc d => union acc d.1) []
  have kept : q ∈ refs := (mem_collect q _ []).mpr (.inr ⟨(ps,false),List.mem_filter.mpr ⟨arg,rfl⟩,borrowed⟩)
  intro early
  have wrong := (List.mem_filter.mp (mem_of_mem_outerOnly early)).2
  change (_ && !(union after refs).contains q) = true at wrong
  have active := (mem_union q after refs).mpr (.inr kept)
  simp [active] at wrong

def places (xs : List Name) : List Expr := xs.map fun x => .place (.var x)

/-- Named arguments are places, so a call over them transfers none. -/
theorem transferredArgs_places (sl : Slots) (part : Bool) :
    ∀ (ps : List Param) (xs : List Name), transferredArgs sl part ps (places xs) = [] := by
  intro ps xs
  induction xs generalizing ps with
  | nil => cases ps <;> rfl
  | cons x xs ih =>
    cases ps with
    | nil => rfl
    | cons prm prms =>
      have h := ih prms
      simp only [places, List.map_cons] at h ⊢
      simp only [transferredArgs]
      rw [h]
      cases prm.conv <;> rfl


theorem direct_inputs (ctx : Ctx) (ps : List Param) (xs : List Name) (prm : Param) (x : Name)
    (part : (prm,x) ∈ ps.zip xs) (byRef : passedByValue ctx.prog prm = false) (normal : ctx.sl.of (.var x) = [.var x]) :
    ([Place.var x],false) ∈ directArgs ctx (places xs) (ps.map (passedByValue ctx.prog)) := by
  induction ps generalizing xs with
  | nil => simp at part
  | cons h hs ih =>
    cases xs with
    | nil => simp at part
    | cons y ys =>
      rcases List.mem_cons.mp part with same | tail
      · cases same
        simp [places,directArgs,lateValue,directOf,normal,indexUses,diff,union,byRef]
      · simp only [places,List.map_cons,directArgs,lateValue,List.headD_cons,List.tail_cons,List.mem_cons]
        exact .inr (ih ys tail)

theorem op_args (ctx : Ctx) (xs : List Name) (after held : List Place) :
    (elabOps ctx (places xs) after held).out = places xs ∧ (elabOps ctx (places xs) after held).dropped = [] := by
  induction xs generalizing after held with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    simp [places,elabOps,lateValue,isGetter,wrapLiteral,elabExpr,elabPlace,literalReads,
      MojoGrimoire.Check.union, List.filter_nil, List.nil_append, List.append_nil]
    exact ih after held

theorem distinct_union (a b : List Place) (ha : a.Nodup) (hb : b.Nodup) : (union a b).Nodup := by
  refine List.nodup_append.mpr ⟨ha,hb.sublist List.filter_sublist,?_⟩
  intro x hx y hy eq
  subst y
  have excluded := (List.mem_filter.mp hy).2
  simp [hx] at excluded

theorem inputs (ctx : Ctx) (xs : List Name) (modes : List Bool) (normal : ∀ x ∈ xs, ctx.sl.of (.var x) = [.var x]) :
    ∀ d ∈ directArgs ctx (places xs) modes, ∃ x ∈ xs, d.1 = [.var x] := by
  induction xs generalizing modes with
  | nil => simp [places,directArgs]
  | cons x xs ih =>
    intro d mem
    have root := normal x List.mem_cons_self
    have tail (y) (has : y ∈ xs) := normal y (List.mem_cons_of_mem _ has)
    change d ∈ directArgs ctx (.place (.var x) :: places xs) modes at mem
    simp only [directArgs,lateValue,Bool.false_eq_true,ite_false,List.mem_cons] at mem
    rcases mem with rfl | rest
    · exact ⟨x,List.mem_cons_self,by simp [directOf,root,indexUses,diff,union]⟩
    · obtain ⟨y,mem,eq⟩ := ih _ tail _ rest
      exact ⟨y,List.mem_cons_of_mem _ mem,eq⟩

theorem distinct_collect (ds : List (List Place × Bool)) (acc : List Place) (initial : acc.Nodup)
    (each : ∀ d ∈ ds, d.1.Nodup) : (ds.foldl (fun found d => union found d.1) acc).Nodup := by
  induction ds generalizing acc with
  | nil => exact initial
  | cons d ds ih => exact ih _ (distinct_union _ _ initial (each d List.mem_cons_self)) (fun e mem => each e (List.mem_cons_of_mem _ mem))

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

theorem retained_arguments (ctx : Ctx) (params : List Param) (args : List Name) (after : List Place) (mid : State)
    (normal : ∀ x ∈ args, ctx.sl.of (.var x) = [.var x])
    (visibleArg : ∀ prm x, (prm,x) ∈ params.zip args → passedByValue ctx.prog prm = false → prm.conv ≠ .out → wholeBinding x mid) :
    Borrowed ctx.prog params (places args) (opDrops ctx.owned (directArgs ctx (places args) (params.map (passedByValue ctx.prog))) after).1 mid := by
  intro prm arg paired used
  have mapped : params.zip (places args) = (params.zip args).map (fun d => (d.1,Expr.place (.var d.2))) := by
    simp [places,List.zip_map_right,Prod.map]
  rw [mapped] at paired
  obtain ⟨⟨p,x⟩,seen,eq⟩ := List.mem_map.mp paired
  cases eq
  have holds : passedByValue ctx.prog p = false ∧ p.conv ≠ .out := by simpa [retainedAtEntry] using used
  have has : x ∈ args := List.of_mem_zip seen |>.2
  have direct := direct_inputs ctx params args p x seen holds.1 (normal x has)
  exact ⟨x,Or.inl rfl,visibleArg p x seen holds.1 holds.2,reserved _ _ _ _ _ direct List.mem_cons_self⟩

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
