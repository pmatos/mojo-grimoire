import MojoGrimoireProofs.Soundness.Ended.Declarations

/-!
The end of a call: a call of the scalar fragment has no temporaries of its own
and writes nothing back.
-/

namespace MojoGrimoire.Soundness.Ended

open MojoGrimoire.Core MojoGrimoire.Interp MojoGrimoire.Check MojoGrimoire.Elab

variable {t T : Thunk (List Name)} {s S s' S' : St} {v : Value} {h h' h'' : Held} {env : Env} {q prog : Program} [NoCopies q] [NoCopies prog]

/-- No argument of the call fills a hidden variable. -/
def NoTemps (hid : CallTemps) : Prop := (∀ l ∈ hid.filled, l = []) ∧ ∀ l ∈ hid.shown, l = []

theorem tempsIn_none {args : List Expr} (none : tempsList args = []) : ∀ a ∈ args, tempsIn a = [] := by
  induction args with
  | nil => simp
  | cons a args ih =>
    rw [tempsList, List.append_eq_nil_iff] at none
    intro b hb
    cases hb with
    | head => exact none.1
    | tail _ hb => exact ih none.2 b hb

theorem callTemps_none {f : Name} {args : List Expr} {post : List Place} (none : tempsList args = [] ∨ post = []) :
    NoTemps (callTemps (.call f args) post) := by
  unfold callTemps
  simp only
  split
  · exact ⟨by simp, by simp⟩
  · rename_i some
    have none : tempsList args = [] := none.resolve_right fun e => some (by rw [e]; rfl)
    refine ⟨?_, ?_⟩ <;>
    · intro l hl
      simp only [List.map_map, List.mem_map, Function.comp_apply] at hl
      obtain ⟨a, ha, rfl⟩ := hl
      rw [tempsIn_none none a ha]
      simp [fillOrder]

theorem NoTemps.flat {hid : CallTemps} (no : NoTemps hid) : (hid.filled ++ hid.shown).flatten = [] := by
  rw [List.flatten_eq_nil_iff]
  intro l hl
  rcases List.mem_append.mp hl with hl | hl
  · exact no.1 l hl
  · exact no.2 l hl

/-- Whether an argument needs no temporary of its call. -/
def Settled (p : Pending) : Prop := (∀ r, p ≠ .arg (.temp r)) ∧ (∀ o, p ≠ .temp o) ∧ ∀ o x, p ≠ .literal o x

theorem madeBy_none {hid : CallTemps} (no : NoTemps hid) {ps : List Pending} (settled : ∀ p ∈ ps, Settled p) (k : Nat) :
    madeBy k hid ps [] = [] := by
  have get {ls : List (List Place)} (no : ∀ l ∈ ls, l = []) (j : Nat) : ls[j]?.getD [] = [] := by
    cases e : ls[j]? with
    | none => rfl
    | some l => exact no l (List.mem_of_getElem? e)
  unfold madeBy
  simp only [inTurn, List.isEmpty_nil, ite_true]
  rw [List.append_eq_nil_iff, List.flatMap_eq_nil_iff, List.flatMap_eq_nil_iff]
  refine ⟨fun j _ => ?_, fun j _ => ?_⟩
  · rw [get no.1, List.map_nil, List.nil_append]
    cases e : ps[j]? with
    | none => rfl
    | some p =>
      have := settled p (List.mem_of_getElem? e)
      split
      · rename_i m; cases m; exact absurd rfl (this.1 _)
      · rfl
  · rw [get no.2, List.map_nil, List.nil_append]
    cases e : ps[j]? with
    | none => rfl
    | some p =>
      have := settled p (List.mem_of_getElem? e)
      split
      · rename_i m; cases m; exact absurd rfl (this.2.1 _)
      · rename_i m; cases m; exact absurd rfl (this.2.2 _ _)
      · rfl

theorem writeBacks_none (destroy : Value → EvalM Unit) : ∀ {as : List Arg} (_ : ∀ a ∈ as, ∀ r b m, a ≠ .tempWith r b m),
    writeBacks destroy as = Pure.pure ()
  | [], _ => rfl
  | a :: as, no => by
    have rest := writeBacks_none destroy fun a ha => no a (.tail _ ha)
    cases a with
    | tempWith r b m => exact absurd rfl (no _ (.head _) _ _ _)
    | _ => simp only [writeBacks, rest, pure_bind]

theorem finishCall_plain {destroy : Value → EvalM Unit} {drop : List Place → EvalM Unit} {early late : List Place} {discard : Bool}
    {hid : CallTemps} (no : NoTemps hid) {ps : List Pending} (settled : ∀ p ∈ ps, Settled p) (res : EvalM Value) {as : List Arg}
    (back : ∀ a ∈ as, ∀ r b m, a ≠ .tempWith r b m) : Interp.finishCall destroy drop early late discard hid [] 0 ps res as = (do
      drop early
      if discard then destroy (← res)
      drop late) := by
  unfold Interp.finishCall
  rw [madeBy_none no settled]
  have turns : turnsAfter 0 [] = [] := rfl
  rw [turns]
  have same : inTurn [] as = as := rfl
  rw [same, writeBacks_none destroy back]
  have made : dropMade destroy (fun x => drop [x]) as [] = Pure.pure () := rfl
  rw [made]
  simp only [pure_bind]
  cases discard <;> simp

theorem Args.settled {S : Array Value} {ps : List Param} {ls : List (Bool × Option Late)} {ms : List Name} {qs Qs : List Pending}
    (a : Args S h env ps ls ms qs Qs) : (∀ p ∈ qs, Settled p) ∧ ∀ p ∈ Qs, Settled p := by
  have waits {own : Bool} {p : Pending} {o : Operand} (w : Waits own p o) : Settled p := by
    cases own
    · rcases w with rfl | ⟨w, rfl, -⟩ <;> simp [Settled]
    · cases w; simp [Settled]
  induction a with
  | nil => exact ⟨by simp, by simp⟩
  | place _ _ _ _ _ ih =>
    exact ⟨List.forall_mem_cons.mpr ⟨by simp [Settled], ih.1⟩, List.forall_mem_cons.mpr ⟨by simp [Settled], ih.2⟩⟩
  | value _ w w' _ _ ih => exact ⟨List.forall_mem_cons.mpr ⟨waits w, ih.1⟩, List.forall_mem_cons.mpr ⟨waits w', ih.2⟩⟩

theorem Given.back {ps : List Param} {ms : List Name} {as : List Arg} (a : Given env ps ms as) :
    ∀ a ∈ as, ∀ r b m, a ≠ .tempWith r b m := by
  induction a with
  | nil => simp
  | place _ _ _ _ _ ih => exact List.forall_mem_cons.mpr ⟨by simp, ih⟩
  | value _ _ _ ih => exact List.forall_mem_cons.mpr ⟨by simp, ih⟩

omit [NoCopies prog] in
omit [NoCopies q] in
/-- The end of a call in both runs. -/
theorem finishSim {n : Nat} {early : List Place} (g : Good s S) (sc : Scope s.store S.store h env)
    (k : drops early h = some h') {w : Value} (f : Flat w) (d : Bool) {hid : CallTemps} {hid' : Nat → CallTemps} (no : NoTemps hid)
    (no' : ∀ N, NoTemps (hid' N))
    {ps ps' : List Pending} (settled : ∀ p ∈ ps, Settled p) (settled' : ∀ p ∈ ps', Settled p) {as : List Arg}
    (back : ∀ a ∈ as, ∀ r b m, a ≠ .tempWith r b m) :
    Sim t T (Interp.finishCall (destroy q n) (dropAll q n env) early [] d hid [] 0 ps (Pure.pure w) as)
      (fun N => Interp.finishCall (destroy prog N) (dropAll prog N env) [] [] d (hid' N) [] 0 ps' (Pure.pure w) as) s S
      fun _ _ s' S' => Moves h h' env s.store S.store s'.store S'.store := by
  rw [finishCall_plain no settled _ back]
  have right (N : Nat) := finishCall_plain (destroy := destroy prog N) (drop := dropAll prog N env) (early := []) (late := [])
    (discard := d) (no' N) settled' (Pure.pure w) back
  simp only [right]
  refine Sim.bindLeft (ownDropAll sc k n) fun _ st fewer => ?_
  refine Sim.bindRight detDropNone ?_
  have good := fewer.good g rfl rfl
  have last : Sim t T (dropAll q n env []) (fun N => dropAll prog N env []) { s with store := st } S
      fun _ _ s' S' => Moves h h' env s.store S.store s'.store S'.store :=
    Sim.apart (ownDropAll fewer.scope rfl n) detDropNone fun _ _ f =>
      ⟨f.good good rfl rfl, (fewer.trans f).moves⟩
  cases d with
  | false => simpa using last
  | true =>
    simp only [ite_true, pure_bind]
    refine Sim.bindLeft (f.ownDestroy q n) fun _ st' e => ?_
    refine Sim.bindRight (f.detDestroy prog) ?_
    have e : st' = st := congrArg St.store e
    subst e
    exact last

end MojoGrimoire.Soundness.Ended
