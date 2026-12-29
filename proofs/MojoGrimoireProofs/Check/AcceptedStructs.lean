import MojoGrimoireProofs.Check.ElaborationSignatureValidity
import MojoGrimoireProofs.Check.ElaborationEntry
import MojoGrimoireProofs.Check.CheckResult
import MojoGrimoire.Check.TypePhase
import MojoGrimoire.Elab.Elaborate

/-!
An accepted program has structs of distinct names, and the type phase
resolves every struct: at its place in the order of the declarations, or
earlier, when another declaration reaches it. Resolving a struct requires
distinct names and declarable types of its fields.
-/

namespace MojoGrimoire.Check.StructsAccepted

open MojoGrimoire.Core MojoGrimoire.Elab

/-- What the resolution of a struct requires of its fields. -/
def Fine (p : Program) (sd : StructDecl) : Prop :=
  (sd.fields.map (·.1)).Nodup ∧ ∀ d ∈ sd.fields, validTy p d.2 (isAppliedName sd.name) = true ∨ d.2 = .noneType

/-- Every struct named in `started` is found with fine fields, except those
of `active`, whose resolution is not complete. The structs of `base` are
among them. -/
def Resolved (p : Program) (active base started : List Name) : Prop :=
  base ⊆ started ∧ ∀ s ∈ started, s ∈ active ∨ ∃ sd, findStruct p s = some sd ∧ Fine p sd

theorem Resolved.refl {p : Program} {active base started : List Name} (h : Resolved p active base started) :
    Resolved p active started started := ⟨List.Subset.refl _, h.2⟩

theorem Resolved.trans {p : Program} {active a b c : List Name} (first : Resolved p active a b)
    (next : Resolved p active b c) : Resolved p active a c := ⟨List.Subset.trans first.1 next.1, next.2⟩

/-- The names of the fields are distinct. -/
theorem fieldNames_ok (p : Program) (sd : StructDecl) :
    Ok (checkFieldDecls p sd).result fun _ => (sd.fields.map (·.1)).Nodup := by
  have names : Ok (checkFieldNames sd *> checkDeinitDecls p sd.name sd.deinitDecls *> checkDelCount sd)
      fun _ => (sd.fields.map (·.1)).Nodup := by
    let P (_ : Unit) : Prop := (sd.fields.map (·.1)).Nodup
    have names : Ok (checkFieldNames sd) P := by
      unfold checkFieldNames
      exact Ok.bind (P := P) (fun u h => EntryPreservation.distinct_of_check _ (by cases u; exact h))
        fun _ distinct _ _ => distinct
    rw [seqRight_eq_bind, seqRight_eq_bind]
    exact Ok.bind (P := P) (Ok.bind names fun _ distinct _ _ => distinct) fun _ distinct _ _ => distinct
  intro u run
  unfold checkFieldDecls at run
  split at run
  · cases run
  · next h => exact names _ h

/-- The types of the fields are declarable. -/
theorem fieldTypes_ok {p : Program} {sd : StructDecl} {resolve : Resolution → Name → Except Rejection Resolution}
    {P : Resolution → Prop} (step : ∀ r v, P r → Ok (resolve r v) P) {initial : Resolution} (start : P initial) :
    Ok (checkFieldTypes p sd resolve initial) fun r => P r ∧ ∀ d ∈ sd.fields, validTy p d.2 (isAppliedName sd.name) = true ∨ d.2 = .noneType := by
  unfold checkFieldTypes
  refine Ok.bind (Ok.forIn_each (P := P) (D := fun d _ => validTy p d.2 (isAppliedName sd.name) = true ∨ d.2 = .noneType) ?_ _ start)
    fun r ⟨pr, all, _⟩ => Ok.pure ⟨pr, all⟩
  rintro ⟨f, t⟩ b hb
  dsimp only
  have valid (h : (validTy p t (isAppliedName sd.name) || t == .noneType && isTupleName sd.name) = true) :
      validTy p t (isAppliedName sd.name) = true ∨ t = .noneType := by
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    exact h.imp_right And.left
  have each (b : Resolution) (hb : P b) : Ok (ForIn.forIn (argumentStructs p (p.structs.length + 1) t) b
      fun v r => do let r ← resolve r v; pure (ForInStep.yield r)) P :=
    Ok.forIn (fun v r hr => Ok.bind (step r v hr) fun _ h => by exact Ok.pure h) _ hb
  repeat' first
    | exact Ok.fail _
    | exact Ok.failBind _ _
    | exact Ok.pure ⟨_, rfl, by assumption, valid (by assumption), fun _ d => d⟩
    | refine Ok.bind (step _ _ (by assumption)) fun _ _ => ?_
    | refine Ok.bind (each _ (by assumption)) fun _ _ => ?_
    | refine Ok.bind (Ok.any _) fun _ _ => ?_
    | refine Ok.ite (fun _ => ?_) (fun _ => ?_)
    | split

set_option hygiene false in
/-- Follows the resolution of a struct, whose steps keep `P`. -/
local macro "resolves" : tactic => `(tactic| repeat' first
  | exact Ok.fail _
  | exact Ok.failBind _ _
  | exact Ok.pure (by assumption)
  | exact Ok.pure (finish _ (by assumption))
  | refine Ok.bind (step _ _ _ _ (by assumption)) fun _ _ => ?_
  | refine Ok.bind (Ok.forIn (P := P) (fun _ _ _ => ?_) _ (by assumption)) fun _ _ => ?_
  | refine Ok.bind (Ok.forIn (P := fun b : Resolution × List (List Name) => P b.1) (fun _ _ _ => ?_) _ (by assumption)) fun _ _ => ?_
  | refine Ok.ite (fun _ => ?_) (fun _ => ?_)
  | refine Ok.bind (Ok.any _) fun _ _ => ?_
  | split
  | dsimp only)

/-- Resolving a struct resolves the structs that it leaves started, and
only adds to them. -/
theorem resolveStruct_ok (p : Program) : ∀ (fuel : Nat) (pending : List PendingStruct) (deferred : Bool)
    (active base : List Name) (r : Resolution) (s : Name), Resolved p active base r.started →
    Ok (resolveStruct p fuel pending deferred r s) fun out =>
      Resolved p active base out.started ∧ ((findStruct p s).isSome → s ∈ out.started) := by
  intro fuel
  induction fuel with
  | zero => intro pending deferred active base r s _; exact Ok.fail _
  | succ fuel ih =>
    intro pending deferred active base r s inv
    unfold resolveStruct
    split
    · next has => exact Ok.pure ⟨inv, fun _ => by simpa using has⟩
    split
    · next none => exact Ok.pure ⟨inv, fun h => by simp [none] at h⟩
    next sd found =>
    let P : Resolution → Prop := fun b => Resolved p (s :: active) (s :: base) b.started
    have step (pending deferred) (b : Resolution) (v : Name) (h : P b) : Ok (resolveStruct p fuel pending deferred b v) P :=
      (ih pending deferred (s :: active) (s :: base) b v h).weaken fun _ h => h.1
    refine Ok.bind (Ok.any _) fun _ _ => ?_
    refine Ok.bind (Ok.any _) fun _ _ => ?_
    have start : P {r with started := s :: r.started} := by
      refine ⟨List.cons_subset_cons _ inv.1, fun x mem => ?_⟩
      rcases List.mem_cons.mp mem with rfl | rest
      · exact .inl List.mem_cons_self
      · exact (inv.2 x rest).imp_left (List.mem_cons_of_mem _)
    refine Ok.bind (Ok.forIn (P := P) (fun v b hb => Ok.bind (step _ _ b v hb) fun _ h => by exact Ok.pure h) _ start) fun r1 h1 => ?_
    refine Ok.bind (fieldNames_ok p sd).mapError fun _ names => ?_
    refine Ok.bind (fieldTypes_ok (step _ _) h1) fun r2 ⟨h2, types⟩ => ?_
    have finish (out : Resolution) (h : P out) :
        Resolved p active base out.started ∧ ((findStruct p s).isSome → s ∈ out.started) := by
      refine ⟨⟨fun x mem => h.1 (List.mem_cons_of_mem _ mem), fun x mem => ?_⟩, fun _ => h.1 List.mem_cons_self⟩
      rcases h.2 x mem with act | fine
      · rcases List.mem_cons.mp act with rfl | act
        · exact .inr ⟨sd, found, names, types⟩
        · exact .inl act
      · exact .inr fine
    dsimp only
    refine Ok.bind (Ok.forIn (P := fun b : Resolution × List Name => P b.1) ?_ _ h2) fun ⟨r3, after⟩ h3 => ?_
    · rintro ⟨f, t⟩ ⟨b, waiting⟩ hb
      resolves
    dsimp only at h3 ⊢
    resolves

/-- Resolving the struct that a signature reaches only adds resolved
structs. -/
theorem resolveReached_ok {p : Program} {base started : List Name} (o : Option Name) (h : Resolved p [] base started) :
    Ok (resolveReached p started o) fun out => Resolved p [] base out ∧
      ∀ s, o = some s → (findStruct p s).isSome → s ∈ out := by
  cases o with
  | none => exact Ok.pure ⟨h, nofun⟩
  | some v =>
    exact Ok.bind (resolveStruct_ok p _ [] false [] base ⟨started, []⟩ v h) fun out ⟨kept, has⟩ =>
      Ok.pure ⟨kept, fun s eq => by cases eq; exact has⟩

theorem resolveArguments_ok {p : Program} {base started : List Name} (t : Ty) (h : Resolved p [] base started) :
    Ok (resolveArguments p started t) (Resolved p [] base) :=
  Ok.foldlM (fun _ _ hb => (resolveReached_ok _ hb).weaken fun _ h => h.1) _ h

/-- Resolving a signature's parameters only adds resolved structs. -/
theorem resolveParams_ok {p : Program} {base : List Name} (who : Name) : ∀ (qs : List Param) (seen started : List Name),
    Resolved p [] base started → Ok (resolveParams p who seen started qs) (Resolved p [] base)
  | [], _, _, h => Ok.pure h
  | q :: qs, seen, started, h => by
    unfold resolveParams
    dsimp only
    repeat' first
      | exact Ok.fail _
      | exact Ok.failBind _ _
      | exact resolveParams_ok who qs _ _ (by assumption)
      | refine Ok.bind ((resolveReached_ok _ (by assumption)).weaken fun _ h => h.1) fun _ _ => ?_
      | refine Ok.bind (resolveArguments_ok _ (by assumption)) fun _ _ => ?_
      | refine Ok.ite (fun _ => ?_) (fun _ => ?_)
      | refine Ok.bind (Ok.pure (P := Resolved p [] base) (by assumption)) fun _ _ => ?_
      | refine Ok.bind (Ok.any _) fun _ _ => ?_
      | split

/-- Resolving a function's signature only adds resolved structs. -/
theorem resolveSignature_ok {p : Program} {base started : List Name} (fd : FunDecl) (h : Resolved p [] base started) :
    Ok (resolveSignature p started fd) (Resolved p [] base) := by
  unfold resolveSignature
  dsimp only
  repeat' first
    | exact Ok.fail _
    | exact Ok.failBind _ _
    | exact Ok.pure (by assumption)
    | refine Ok.bind (resolveParams_ok _ _ _ _ (by assumption)) fun _ _ => ?_
    | refine Ok.bind ((resolveReached_ok _ (by assumption)).weaken fun _ h => h.1) fun _ _ => ?_
    | refine Ok.bind (resolveArguments_ok _ (by assumption)) fun _ _ => ?_
    | refine Ok.ite (fun _ => ?_) (fun _ => ?_)
    | refine Ok.bind (Ok.any _) fun _ _ => ?_
    | split

/-- Resolving a declaration only adds resolved structs. -/
theorem resolveDecl_ok {p : Program} {base started : List Name} (d : Decl) (h : Resolved p [] base started) :
    Ok (resolveDecl p started d) (Resolved p [] base) := by
  unfold resolveDecl
  split <;> split
  · exact resolveSignature_ok _ h
  · exact Ok.pure h
  · exact (resolveReached_ok _ h).weaken fun _ h => h.1
  · exact Ok.pure h

/-- What the loop over the declarations carries: the missing returns, the
functions seen, the structs whose members wait, the structs resolved, and
whether the main file is not over. -/
abbrev Acc := List Rejection × List Name × List (StructDecl × List Member) × List Name × Bool

/-- A program whose names pass their check declares each struct once. -/
theorem fileNames_ok (p : Program) : Ok (checkFileNames p) fun _ => (p.structs.map (·.name)).Nodup := by
  unfold checkFileNames
  exact Ok.bind (fun u h => EntryPreservation.distinct_of_check _ (by cases u; exact h)) fun _ distinct _ _ => distinct

/-- The structs of a program that passes the type phase have distinct
names, and each whose name names no origins is resolved. -/
theorem checkTypes_ok (p : Program) (strict : Bool) (resolved : Resolutions) :
    Ok (checkTypes p strict resolved) fun _ => (p.structs.map (·.name)).Nodup ∧
      ∀ i ms sd, Decl.struct i ms ∈ typeOrder p → p.structs[i]? = some sd → sd.name.endsWith "}" = false →
        ∃ sd', findStruct p sd.name = some sd' ∧ Fine p sd' := by
  unfold checkTypes
  dsimp only
  refine Ok.bind (Ok.mapError (fileNames_ok p)) fun _ distinct => ?_
  refine Ok.bind (Ok.any _) fun _ _ => ?_
  let D (d : Decl) (b : Acc) : Prop := ∀ i ms sd, d = .struct i ms → p.structs[i]? = some sd →
    sd.name.endsWith "}" = false → sd.name ∈ b.2.2.2.1
  refine Ok.bind (Ok.forIn_each (P := fun b : Acc => Resolved p [] [] b.2.2.2.1) (D := D) ?_ _
    ⟨List.nil_subset _, nofun⟩) fun out ⟨kept, all, _⟩ => ?_
  · rintro d ⟨missing0, seen, declared0, started, inMain0⟩ h
    have here := h.refl
    have done {c : Acc} (kept : Resolved p [] started c.2.2.2.1) (dx : D d c) :
        ∃ c', ForInStep.yield c = .yield c' ∧ Resolved p [] [] c'.2.2.2.1 ∧ D d c' ∧
          ∀ a', D a' (missing0, seen, declared0, started, inMain0) → D a' c' :=
      ⟨c, rfl, ⟨List.nil_subset _, kept.2⟩, dx, fun a' d i ms sd eq at_ own => kept.1 (d i ms sd eq at_ own)⟩
    dsimp only
    cases d with
    | func i =>
      dsimp only
      repeat' first
        | with_reducible exact Ok.failBind _ _
        | with_reducible refine Ok.ite (fun _ => ?_) (fun _ => ?_)
        | with_reducible refine Ok.bind (resolveDecl_ok _ here) fun _ _ => ?_
        | with_reducible refine Ok.bind (Ok.any _) fun _ _ => ?_
        | (with_reducible refine Ok.pure ?_
           first | exact done here nofun | exact done ‹Resolved p [] started _› nofun)
        | split
    | struct i ms =>
      have placed {out : List Name} {sd : StructDecl} (at_ : p.structs[i]? = some sd)
          (has : ∀ s, some sd.name = some s → (findStruct p s).isSome → s ∈ out) (m n k l) :
          D (.struct i ms) (m, n, k, out, l) := by
        rintro i' ms' sd' ⟨⟩ found own
        cases Option.some.inj (at_.symm.trans found)
        refine has _ rfl ?_
        obtain ⟨other, first⟩ := Option.isSome_iff_exists.mp
          (List.find?_isSome.mpr ⟨sd, List.mem_of_getElem? at_, by simp⟩ : (p.structs.find? (·.name == sd.name)).isSome)
        simp only [findStruct, heldStruct_own own, first, Option.isSome_some]
      have absent (none : ∀ sd, p.structs[i]? = some sd → False) (b : Acc) : D (.struct i ms) b := by
        rintro i' ms' sd' ⟨⟩ found _
        exact (none _ found).elim
      dsimp only
      have root (sd : StructDecl) := resolveReached_ok (some sd.name) here
      have last (inMain : Bool) (missing) (declared) : Ok (match p.structs[i]? with
          | some sd => do
            let started ← resolveDecl p started (.struct i ms)
            pure (ForInStep.yield (missing, seen, (sd, ms) :: declared, started, inMain))
          | x => pure (ForInStep.yield (missing, seen, declared, started, inMain)))
          fun r => ∃ c : Acc, r = .yield c ∧ Resolved p [] [] c.2.2.2.1 ∧ D (.struct i ms) c ∧
            ∀ a', D a' (missing0, seen, declared0, started, inMain0) → D a' c := by
        split
        · next sd at_ =>
          have step : resolveDecl p started (.struct i ms) = resolveReached p started (some sd.name) := by
            simp only [resolveDecl, at_]
          exact Ok.bind (step ▸ root sd) fun out ⟨kept, has⟩ => Ok.pure (done kept (placed at_ has _ _ _ _))
        · next none => exact Ok.pure (done here (absent none _))
      refine Ok.ite (fun _ => Ok.bind (Ok.any _) fun _ _ => last _ _ _) (fun _ => last _ _ _)
  · refine (Ok.any _).weaken fun _ _ => ⟨distinct, fun i ms sd mem at_ own => ?_⟩
    exact (kept.2 _ (all _ mem i ms sd rfl at_ own)).resolve_left (by simp)

/-- An accepted program passes the type phase. -/
theorem accepted_types {p : Program} (ok : checkProgram p = .ok ()) : ∃ missing, checkTypes p false = .ok missing := by
  have checked : Ok (checkProgram p) fun _ => ∃ missing, checkTypes p false = .ok missing := by
    refine Ok.bind (P := fun _ => ∃ missing, checkTypes p false = .ok missing) ?_ fun _ typed _ _ => typed
    intro missing decls
    simp only [checkDecls] at decls
    split at decls
    · next types =>
      cases h : checkTypes p false with
      | error e => simp only [h] at types; cases types
      | ok missing => exact ⟨missing, rfl⟩
    · split at decls <;> cases decls
  exact checked () ok

/-- Every struct has a place in the order of the declarations. -/
theorem schedule_struct (p : Program) (i : Nat) (sd : StructDecl) (hs : p.structs[i]? = some sd) :
    ∃ ms, Decl.struct i ms ∈ p.declOrder := by
  have idx := TempPrefixPreservation.range_of_get hs
  unfold Program.declOrder
  split
  · rename_i h
    simp only [Bool.and_eq_true] at h
    have ok := h.2
    simp only [Program.completeOrder, Bool.and_eq_true, List.size_toArray] at ok
    have mem := (completeIndices_perm ok.1.2).mem_iff.mpr idx
    obtain ⟨d, hd, shape⟩ := List.mem_filterMap.mp mem
    cases d with
    | func k => cases shape
    | struct k ms => cases shape; exact ⟨ms, hd⟩
  · refine ⟨sd.defaultMembers, ?_⟩
    apply List.mem_append_left; apply List.mem_map.mpr; refine ⟨(i, sd), ?_, rfl⟩
    apply List.mem_iff_getElem?.mpr
    exact ⟨i, List.getElem?_zip_eq_some.mpr ⟨List.getElem?_range (List.mem_range.mp idx), hs⟩⟩

theorem find_unique (structs : List StructDecl) (distinct : (structs.map (·.name)).Nodup) (sd : StructDecl)
    (mem : sd ∈ structs) : structs.find? (·.name == sd.name) = some sd := by
  induction structs with
  | nil => cases mem
  | cons a rest ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp distinct
    rcases List.mem_cons.mp mem with rfl | later
    · simp
    · have ne : a.name ≠ sd.name := fun eq => fresh (List.mem_map.mpr ⟨sd, later, eq.symm⟩)
      simp [ne, ih tail later]

/-- In an accepted program the name of a struct that names no origins finds it, its fields have
distinct names, and their types are declarable. -/
theorem accepted_struct {p : Program} (ok : checkProgram p = .ok ()) {sd : StructDecl}
    (own : sd.name.endsWith "}" = false) (mem : sd ∈ p.structs) : findStruct p sd.name = some sd ∧ Fine p sd := by
  obtain ⟨missing, typed⟩ := accepted_types ok
  obtain ⟨names, resolved⟩ := checkTypes_ok p false _ missing typed
  have found : findStruct p sd.name = some sd := by simp only [findStruct, heldStruct_own own, find_unique _ names sd mem]
  obtain ⟨i, at_⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨ms, sched⟩ := schedule_struct p i sd at_
  obtain ⟨sd', found', fine⟩ := resolved i ms sd ((typeOrder_perm p).mem_iff.mpr sched) at_ own
  rw [found] at found'
  cases found'
  exact ⟨found, fine⟩

end MojoGrimoire.Check.StructsAccepted
