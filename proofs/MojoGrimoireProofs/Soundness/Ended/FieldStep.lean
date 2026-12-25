import MojoGrimoireProofs.Soundness.Ended.ElementStep
import MojoGrimoireProofs.Soundness.Ended.SelfScope
import MojoGrimoireProofs.Soundness.Ended.Lending

/-!
The assignment of a field of the struct that an initializer makes, in both runs.
-/

namespace MojoGrimoire.Soundness.Ended

open MojoGrimoire.Core MojoGrimoire.Interp MojoGrimoire.Check MojoGrimoire.Elab

variable {t T : Thunk (List Name)} {s S s' S' : St} {v : Value} {h h' h'' : Held} {env : Env} {q prog : Program} {κ : Ctx} {p : Place}
  {a : Parts} {b : Binding}

/-- A value whose end does nothing: it is empty, or takes no function of the program to end. -/
def Quiet (q : Program) (w : Value) : Prop := w.empty = true ∨ Whole q w

/-- What a part held that an assignment may fill: all of its values or none. -/
theorem quiet_part {w : Value} (ok : a = a.all true ∨ a = a.all false ∧ a.solid = true) (whole : ∀ {w}, Fits (a.all true) w → Whole q w)
    (fits : Fits a w) : Quiet q w := by
  by_cases all : a = a.all true
  · exact .inr (whole (all ▸ fits))
  · obtain ⟨none, solid⟩ := ok.resolve_left all
    exact .inl (Fits.none solid (fun s e => all (by rw [e]; rfl)) (none ▸ fits))

theorem storeMoved_still (moves : ownsInits prog false = false) (n : Nat) (ev : Evaluators) (e : Expr) (w : Value) (r : Ref) :
    storeMoved prog n ev env p e w r = (do
      let old ← inspectRef r
      writeRef r w.narrow
      let kept ← keepsBytes r old
      if (old.empty || kept) = true then Pure.pure () else ev.destroy old) := by
  unfold storeMoved
  simp only [moves, Bool.false_and, Bool.false_eq_true, ite_false, bind_pure_unit]

theorem ownPutPart (moves : ownsInits q false = false) {r : Ref} {old w v' : Value} (cell : s.store[r.loc]? = some v) (part : v.get r.path = some old)
    (quiet : Quiet q old) (set : v.set r.path w.narrow = some v') (n : Nat) (e : Expr) :
    Own t (putIn q n env p e w r) s fun _ s' => s' = { s with store := s.store.set! r.loc v' } := by
  unfold putIn
  rw [storeMoved_still moves]
  refine (sureInspect cell part).own.and fun o st ⟨e, e'⟩ => ?_
  subst e
  cases (congrArg St.store e' : st = _)
  refine (sureWrite cell set).own.and fun _ st ⟨_, e⟩ => ?_
  cases (congrArg St.store e : st = _)
  obtain ⟨b, kept⟩ := sureKept (T := t) (S := { s with store := s.store.set! r.loc v' }) r o
  refine kept.own.and fun _ st ⟨e, e'⟩ => ?_
  subst e
  cases (congrArg St.store e' : st = _)
  split
  · exact .pure rfl
  · rename_i no
    cases n with
    | zero => exact Own.fuel
    | succ n => exact (quiet.resolve_left fun e => no (by rw [e]; rfl)).ownDestroy n

theorem detPutPart (moves : ownsInits q false = false) {r : Ref} {old w v' : Value} (cell : S.store[r.loc]? = some v) (part : v.get r.path = some old)
    (quiet : Quiet q old) (set : v.set r.path w.narrow = some v') (e : Expr) :
    Det T (fun n => putIn (stripProgram q) n env p e w r) S () { S with store := S.store.set! r.loc v' } := by
  unfold putIn
  simp only [storeMoved_still (strip_moves moves)]
  refine (sureInspect cell part).det.bind ((sureWrite cell set).det.bind ?_)
  obtain ⟨b, kept⟩ := sureKept (T := T) (S := { S with store := S.store.set! r.loc v' }) r old
  refine kept.det.bind ?_
  split
  · exact .pure
  · rename_i no
    exact Det.succ (quiet.resolve_left fun e => no (by rw [e]; rfl)).detDestroy

/-- Both runs write the same value to a part of the struct that an initializer makes. -/
theorem partStore {n : Nat} {w : Value} (moves : ownsInits q false = false) (is : h.at p = some a) (mine : h.mine (root p) = true)
    (field : way p ≠ []) (ok : a = a.all true ∨ a = a.all false ∧ a.solid = true) (whole : ∀ {w}, Fits (a.all true) w → Whole q w)
    (fits : Fits (a.all true) w.narrow) (same : stripPlace p = p) (e e' : Expr) {k K : Array Value}
    (g : Good s S) (sc : Scope s.store S.store h env) (i : In κ env) (f : Frame κ s.store S.store) (le : Both κ k K s.store S.store) :
    Sim t T (do let r ← placeRef q n env p; putIn q n env p e w r; Pure.pure env)
      (fun N => do let r ← placeRef (stripProgram q) N env p; putIn (stripProgram q) N env p e' w r; Pure.pure env) s S
      (Left κ (some (changeAt h p (·.all true))) env k K) := by
  obtain ⟨b, r, look, ⟨v, old, cell, cell', -, part, filled₀⟩, own, det, -, way⟩ := lentRef (q := q) (prog := stripProgram q) (t' := t) (T := T) sc is
  rw [same] at det
  obtain ⟨⟨t₀, parts, -⟩, -⟩ := at_way is
  obtain ⟨b', look', out, -⟩ := sc.self parts mine
  cases look'.symm.trans look
  have path := (i.mine _ (mem_of_lookup look) out).2
  have path : r.path = steps p := by rw [way]; simp only [onward]; rw [path, List.nil_append]
  have loc : r.loc = b.ref.loc := by rw [way]; rfl
  obtain ⟨v', set, now, left⟩ := written_left (·.all true) sc i f is mine field fits look (loc ▸ cell) (loc ▸ cell')
  rw [← path] at set
  have quiet := quiet_part ok whole filled₀
  have one := stored_set (v := v') cell
  have one' := stored_set (v := v') cell'
  have other : isStruct v' = false → Plain v' := fun no => by rw [now] at no; cases no
  refine Sim.bindLeft (own n) fun r' st ⟨e₁, e₂⟩ => ?_
  subst e₁
  cases (congrArg St.store e₂ : st = _)
  refine Sim.bindRight det ?_
  refine Sim.bindLeft (ownPutPart moves cell part quiet set n e) fun _ st e₁ => ?_
  cases (congrArg St.store e₁ : st = _)
  refine Sim.bindRight (detPutPart moves cell' part quiet set e') (.pure ⟨g.output, g.system, one.size.trans (g.size.trans one'.size.symm),
    one.plain other g.left, one'.plain other g.right⟩ ?_)
  rw [loc]
  exact left le

/-- The place of a struct, or of a field of one, holds no index, so that the run without ends has the same. -/
theorem at_same (index : Expr → EvalM Int) (locate : Place → EvalM Ref) : ∀ {p : Place} {t : Parts}, h.at p = some t →
    stripPlace p = p ∧ fixIndices index locate p = Pure.pure p
  | .var x, _, _ => ⟨by rw [stripPlace], by rw [fixIndices]⟩
  | .field p f, t, k => by
    rw [Held.at] at k
    split at k
    · cases k
    obtain ⟨t₁, k, -⟩ := Option.bind_eq_some_iff.mp k
    obtain ⟨a, b⟩ := at_same index locate k
    exact ⟨by rw [stripPlace, a], by rw [fixIndices, b, pure_bind]⟩
  | .index .., _, k | .transferred _, _, k | .deref .., _, k => by simp [Held.at] at k

/-- What an assignment to a field does. -/
theorem assign_field {n : Nat} {p : Place} {f : Name} (is : h.at (.field p f) = some a) (look : env.lookup (root p) = some b) (al : b.alias = false) (e : Expr)
    (no : assignsSelf (.field p f) e = false) (value : Expr → EvalM Value) :
    (do if assignsSelf (.field p f) e = true then storeSelf prog n (evaluators prog n env) env (.field p f)
        else
          assignTo prog env (placeRef prog n env) (evalOperand prog n env) (loadOperand prog n env) (evalExpr prog n env) value
            (loadGetter prog n env) (storeMoved prog n (evaluators prog n env) env (.field p f) e) (.field p f) e
        Pure.pure env : EvalM Env) = (do
      let v ← value e
      let r ← placeRef prog n env (.field p f)
      putIn prog n env (.field p f) e v r
      Pure.pure env) := by
  have name := (at_way is).2.2.2
  unfold assignTo putIn
  simp only [no, name, root, look, Option.any_some, al, Bool.false_eq_true, ite_false, Interp.intElem, (at_same _ _ is).2,
    pure_bind, locatedDrops_self, bind_assoc]

/-- The value of an assignment that makes a struct. -/
theorem madeValue {n : Nat} [NoCopies q] (M : ∀ m < n, MadeOk q m) {c : Name} {e : Expr} (acc : made q h c e = some h') (parts : structParts q c = some a)
    (g : Good s S) (sc : Scope s.store S.store h env) :
    Sim t T (evalExpr q n env e true) (fun N => evalExpr (stripProgram q) N env (stripExpr e) true) s S
      fun v w s' S' => v = w ∧ Fits a v ∧ Moves h h' env s.store S.store s'.store S'.store := by
  cases n with
  | zero => exact Sim.fuel
  | succ n =>
    refine Sim.succ ?_
    obtain ⟨args, is, named, strip⟩ := made_shape acc
    have left : evalExpr q (n + 1) env e true = nested 1 (valueOf q n env (evalResult q n env e false true)) := by
      cases is with
      | call => exact evalExpr_call .call n env true
      | @ends _ args pre early post =>
        have same : explicitBuiltinCopy q env (.withDrops (.call c args) pre early post) = .withDrops (.call c args) pre early post := rfl
        simp only [evalExpr, same, valueOf]
        congr 2
    rw [left]
    simp only [strip, evalExpr_call .call]
    refine Sim.level ?_
    have sim := M n (Nat.lt_succ_self n) (t := t) (T := T) true true acc parts g sc
    rw [strip] at sim
    refine sim.bind fun r r' s' S' g ⟨v, e, e', _, fits, m⟩ => ?_
    subst e e'
    exact .pure g ⟨rfl, fits, m⟩

/-- The statement `self.f = e`, where the value is a number or a truth value, or a new struct. -/
theorem fieldStep {n : Nat} {p : Place} {f : Name} {e : Expr} {x : After} (moves : ownsInits q false = false) (is₀ : h.at (.field p f) = some a)
    (no : assignsSelf (.field p f) e = false) (no' : assignsSelf (.field p f) (stripExpr e) = false)
    (un : (Stmt.assign (.field p f) e).unmade? = none) (un' : (Stmt.assign (.field p f) (stripExpr e)).unmade? = none)
    (ok : a = a.all true ∨ a = a.all false ∧ a.solid = true) (whole : ∀ {w}, Fits (a.all true) w → Whole q w)
    (k : filled (.field p f) a h' = some x)
    (sc : Scope s.store S.store h env) (i : In κ env) (fr : Frame κ s.store S.store)
    (value : Sim t T (evalExpr q n env e true) (fun N => evalExpr (stripProgram q) N env (stripExpr e) true) s S
      fun v w s' S' => v = w ∧ Fits (a.all true) v.narrow ∧ Moves h h' env s.store S.store s'.store S'.store) :
    Sim t T (execStmt q (n + 1) false env (.assign (.field p f) e)) (fun N => execStmt (stripProgram q) (N + 1) false env
      (.assign (.field p f) (stripExpr e))) s S (Left κ x env s.store S.store) (Back κ s.store S.store) := by
  unfold filled at k
  simp only [Option.ite_none_right_eq_some, Bool.and_eq_true, beq_iff_eq, Option.some.injEq] at k
  obtain ⟨⟨is, mine⟩, rfl⟩ := k
  obtain ⟨⟨t₀, parts, -⟩, -⟩ := at_way is₀
  obtain ⟨b, look, al, -⟩ := sc.struct parts
  simp only [execStmt, un, un', assign_field is₀ look al e no, assign_field is₀ look al (stripExpr e) no']
  refine Sim.level (Sim.noReturn ?_)
  refine value.bind fun v w s' S' g' ⟨e₁, fits, m⟩ => ?_
  subst e₁
  exact partStore moves is mine (by simp [way]) ok whole fits (at_same (fun _ => Pure.pure 0) (fun _ => Pure.pure b.ref) is).1 _ _ g' m.scope i (m.frame sc i fr)
    (.of m.grown m.grown')

theorem set_set_part {w u : Value} : ∀ {fs : List Name} {v v₁ v₂ : Value}, v.set (fs.map .field) u = some v₁ → v.set (fs.map .field) w = some v₂ →
    v₁.set (fs.map .field) w = some v₂
  | [], v, v₁, v₂, _, k => by simpa [Value.set_nil] using k
  | f :: fs, v, v₁, v₂, k, k' => by
    cases v with
    | struct s gs =>
      simp only [List.map_cons, Value.set_field, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at k k'
      obtain ⟨o, look, n₁, e₁, rfl⟩ := k
      obtain ⟨o', look', n₂, e₂, rfl⟩ := k'
      rw [look] at look'; cases look'
      have look₁ : (gs.map fun (g, u) => if g == f then (g, n₁) else (g, u)).lookup f = some n₁ := by
        clear e₁ e₂
        induction gs with
        | nil => cases look
        | cons p gs ih =>
          obtain ⟨g, u⟩ := p
          rw [List.lookup_cons] at look
          rw [List.map_cons]
          by_cases same : g = f
          · subst same; simp
          · have e : (f == g) = false := by simpa using fun h : f = g => same h.symm
            rw [e] at look
            simp only [show (g == f) = false by simpa using same, Bool.false_eq_true, ite_false, List.lookup_cons, e]
            exact ih look
      simp only [List.map_cons, Value.set_field, look₁, set_set_part e₁ e₂, Option.bind_eq_bind, Option.bind_some, Option.pure_def, List.map_map]
      congr 3
      funext ⟨g, u⟩
      by_cases same : g = f <;> simp [same]
    | _ => simp [Value.set_field] at k

/-- A value that is taken out of a part of a struct and put back. -/
theorem sureSelf (moves : ownsInits prog false = false) {n : Nat} {ev : Evaluators} {u : Option Ty} {r : Ref} {w v' : Value} {fs : List Name} (cell : S.store[r.loc]? = some v)
    (path : r.path = fs.map .field) (part : v.get r.path = some w) (full : w.initialized = true) (blank : (v.set r.path w.blank).isSome = true)
    (set : v.set r.path w = some v') :
    Sure T (backIn prog n ev u r) S () { S with store := S.store.set! r.loc v' } := by
  obtain ⟨v₁, blank⟩ := Option.isSome_iff_exists.mp blank
  unfold backIn Interp.take Interp.moved
  simp only [moves, Bool.false_eq_true, ite_false, lift_bind, lift_pure, bind_assoc, pure_bind]
  refine (Has.readWhole ⟨v, cell, part⟩ full true).bind ((sureWrite cell blank).bind ?_)
  have lt := (Array.getElem?_eq_some_iff.mp cell).1
  have := sureWrite (T := T) (S := { S with store := S.store.set! r.loc v₁ }) (r := r) (u := w) (v := v₁) (v' := v')
    (by simp only [get_set, lt, and_self, ite_true]) (by rw [path] at blank set ⊢; exact set_set_part blank set)
  have twice : (S.store.set! r.loc v₁).set! r.loc v' = S.store.set! r.loc v' := by simp
  rw [← twice]
  exact this

/-- The statement `self.f = self.f`. -/
theorem fieldSelf {n : Nat} {p : Place} {f : Name} {x : After} (moves : ownsInits q false = false) (is : h.at (.field p f) = some (.leaf true))
    (self : assignsSelf (.field p f) (.place (.field p f)) = true) (k : filled (.field p f) (.leaf true) h = some x)
    (g : Good s S) (sc : Scope s.store S.store h env) (i : In κ env) (fr : Frame κ s.store S.store) :
    Sim t T (execStmt q (n + 1) false env (.assign (.field p f) (.place (.field p f)))) (fun N => execStmt (stripProgram q) (N + 1) false env
      (.assign (.field p f) (stripExpr (.place (.field p f))))) s S (Left κ x env s.store S.store) (Back κ s.store S.store) := by
  unfold filled at k
  simp only [Option.ite_none_right_eq_some, Bool.and_eq_true, beq_iff_eq, Option.some.injEq] at k
  obtain ⟨⟨-, mine⟩, rfl⟩ := k
  have unmade : (Stmt.assign (.field p f) (.place (.field p f))).unmade? = none := rfl
  have same := (at_same (fun _ => Pure.pure 0) (fun _ => Pure.pure ⟨0, []⟩) is).1
  simp only [stripExpr, same, execStmt, unmade, self, ite_true]
  refine Sim.level (Sim.noReturn ?_)
  obtain _ | n := n
  · exact Sim.fuel
  refine Sim.succ ?_
  simp only [storeSelf_eq, bind_assoc]
  obtain ⟨b, r, look, ⟨v, w, cell, cell', -, part, filled₀⟩, own, det, -, way₁⟩ := lentRef (q := q) (prog := stripProgram q) (t' := t) (T := T) sc is
  rw [same] at det
  obtain ⟨⟨t₀, parts, -⟩, -, steps₁, -⟩ := at_way is
  obtain ⟨b', look', out, -⟩ := sc.self parts mine
  cases look'.symm.trans look
  have path := (i.mine _ (mem_of_lookup look) out).2
  have path : r.path = steps (.field p f) := by rw [way₁]; simp only [onward]; rw [path, List.nil_append]
  have loc : r.loc = b.ref.loc := by rw [way₁]; rfl
  have kept : Kept w := by simpa [Fits] using filled₀
  obtain ⟨v', set, now, left⟩ := written_left (·.all true) sc i fr is mine (by simp [way]) (w := w) (by simpa [Parts.all, Fits] using kept) look (loc ▸ cell) (loc ▸ cell')
  obtain ⟨v₁, blank, -⟩ := written_left (w := .uninit) (·.all false) sc i fr is mine (by simp [way]) (by simp [Parts.all, Fits]) look (loc ▸ cell) (loc ▸ cell')
  rw [← path] at set blank
  have none : w.blank = .uninit := by
    have := kept.1
    cases w <;> first | rfl | simp [Flat] at this
  have blank : (v.set r.path w.blank).isSome = true := by rw [none, blank]; rfl
  have way₂ := path.trans steps₁
  have one := stored_set (v := v') cell
  have one' := stored_set (v := v') cell'
  have other : isStruct v' = false → Plain v' := fun no => by rw [now] at no; cases no
  refine Sim.bindLeft (own n) fun r' st ⟨e₁, e₂⟩ => ?_
  subst e₁
  cases (congrArg St.store e₂ : st = _)
  refine Sim.bindRight det ?_
  refine Sim.bindLeft (sureSelf moves cell way₂ part kept.1.initialized blank set).own fun _ st ⟨_, e₁⟩ => ?_
  cases (congrArg St.store e₁ : st = _)
  have right (N : Nat) := sureSelf (T := T) (n := N + 1) (ev := evaluators (stripProgram q) (N + 1) env)
    (u := Interp.placeTy (stripProgram q) env (.field p f)) (strip_moves moves) cell' way₂ part
    kept.1.initialized blank set
  refine Sim.bindRight (b := ()) (S' := { S with store := S.store.set! r'.loc v' }) ⟨0, fun N D _ _ => right N D⟩ (.pure ⟨g.output, g.system,
    one.size.trans (g.size.trans one'.size.symm), one.plain other g.left, one'.plain other g.right⟩ ?_)
  rw [loc]
  exact left .refl

end MojoGrimoire.Soundness.Ended
