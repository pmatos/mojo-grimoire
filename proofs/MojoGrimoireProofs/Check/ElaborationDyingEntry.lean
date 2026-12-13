import MojoGrimoireProofs.Check.ElaborationDeinitEntry

/-!
A variable may end whole, after the destruction of an owned value, or
destroyed field by field, as `self` in a destructor or a `deinit`
parameter of a method (#842). The entry of a function drops whole owned
or mutable variables and the fields of its `deinit` parameters in any
order; each drop passes the checker, and when each whole variable dropped
is owned, every variable may still end afterwards (#919).
-/

namespace MojoGrimoire.Check.FunctionExitPreservation

open MojoGrimoire.Core MojoGrimoire.Elab
open SlotPreservation ElaborationFrame EntryPreservation ReceiverPreservation

/-- All variables may end whole, after destruction of an owned value, or
destroyed field by field. -/
inductive Complete : VarState → Prop where
  | present (x : Name) (ty : Ty) (access : Access) (ordinary : access ≠ .constructing) : Complete (whole x ty access)
  | consumed (x : Name) (ty : Ty) : Complete (vacant x ty [[]] .owned)
  | fieldwise (v : VarState) (ds : List Name) (fw : Fieldwise v ds) : Complete v

theorem complete_end (p : Program) (v : VarState) (complete : Complete v) : checkEnd p v = pure () := by
  cases complete with
  | present x t a _ => simp [checkEnd, whole, cannotEnd, partlyBuilt]
  | consumed x t => simp [checkEnd, vacant, cannotEnd, partlyBuilt]
  | fieldwise v ds fw => exact fieldwise_end p v ds fw

theorem complete_param (v : VarState) (complete : Complete v) (param : (v.access == .mutable) = true ∨ (v.access == .constructing) = true) :
    v.uninit = [] ∧ v.pieces = [] := by
  cases complete with
  | present x ty a _ => exact ⟨rfl,rfl⟩
  | consumed x ty => change false = true ∨ false = true at param; simp at param
  | fieldwise v ds fw => rw [fw.dying] at param; change false = true ∨ false = true at param; simp at param

theorem pure_forIn {α : Type} (ls : List α) (step : α → PUnit → CheckM (ForInStep PUnit))
    (ok : ∀ a ∈ ls, step a .unit = pure (.yield .unit)) :
    forIn ls PUnit.unit step = pure .unit := by
  induction ls with
  | nil => rfl
  | cons a rest ih =>
    rw [List.forIn_cons, ok _ List.mem_cons_self]
    exact ih (fun x mem => ok x (List.mem_cons_of_mem _ mem))

theorem complete_exit (p : Program) (s : State) (ready : ∀ v ∈ s.vars, Complete v) :
    (checkExit p).run s = .ok ((),s) := by
  unfold checkExit flowCheck flowCheckAt
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  split
  next _ =>
    let prms := (s.vars.reverse.filter (·.access == .mutable)) ++ s.vars.filter (·.access == .constructing)
    have hp (v : VarState) (mem : v ∈ prms) : v.uninit = [] ∧ v.pieces = [] := by
      simp only [prms,List.mem_append,List.mem_filter,List.mem_reverse] at mem
      rcases mem with ⟨inVars,m⟩ | ⟨inVars,c⟩
      · exact complete_param v (ready v inVars) (.inl m)
      · exact complete_param v (ready v inVars) (.inr c)
    have he (v : VarState) (mem : v ∈ s.vars) := complete_end p v (ready v mem)
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    change ((forIn prms PUnit.unit _ >>= fun _ => forIn s.vars PUnit.unit _ >>= fun _ => pure () : CheckM Unit).run s) = _
    rw [pure_forIn prms _ (by intro v h; obtain ⟨a,b⟩ := hp v h; simp [a,b])]
    simp only [pure_bind]
    rw [pure_forIn s.vars _ (by intro v h; rw [he v h]; split <;> rfl)]
    rfl
  next _ => rfl

def EndState (s : State) : Prop := ∀ v ∈ s.vars, Complete v

def OwnedReady (x : Name) (s : State) : Prop := ∃ t, visible x s = some (whole x t .owned)

/-- An owned variable is ready for destruction. -/
theorem OwnedReady.ready {x : Name} {s : State} (owned : OwnedReady x s) : Ready x s :=
  let ⟨t, seen⟩ := owned
  ⟨t, .owned, .inl rfl, seen⟩

theorem consume (p : Program) (s : State) (x : Name) (phase : s.phase ≠ .inst) (ready : Ready x s) :
  ∃ t, (checkDrop p (.var x) false).run s = .ok ((),t) ∧ t.phase = s.phase ∧ t.live = s.live ∧ t.events = s.events ∧
    (OwnedReady x s → EndState s → EndState t) ∧ ∀ y, x ≠ y → visible y t = visible y s := by
  obtain ⟨ty, access, own, found⟩ := ready
  obtain ⟨_, pre, post, hv, skip⟩ := List.find?_eq_some_iff_append.mp found
  let t := {s with vars := pre ++ vacant x ty [[]] access :: post}
  have exactDrop := drop_whole p s x ty access pre post (by simpa using skip) own phase false
  have same : {s with vars := pre ++ whole x ty access :: post} = s := by rw [← hv]
  rw [same] at exactDrop
  refine ⟨t,exactDrop,rfl,rfl,rfl,?_,fun y h => checkDrop_keeps p y (.var x) false none h s () t exactDrop⟩
  intro ⟨ty', owned⟩ ends v mem
  have isOwned : access = .owned := by
    rw [found] at owned
    exact congrArg VarState.access (Option.some.inj owned)
  subst isOwned
  change v ∈ pre ++ vacant x ty [[]] :: post at mem
  rcases List.mem_append.mp mem with left | right
  · exact ends v (hv ▸ List.mem_append_left _ left)
  · rcases List.mem_cons.mp right with rfl | rest
    · exact .consumed _ _
    · exact ends v (hv ▸ List.mem_append_right _ (List.mem_cons_of_mem _ rest))

/-- The structs of the program `p` declare the same fields in `env`. -/
def SameFields (p env : Program) : Prop :=
  ∀ s sd, findStruct p s = some sd → ∃ sd', findStruct env s = some sd' ∧ sd'.fields = sd.fields

theorem sameFields_refl (p : Program) : SameFields p p := fun _ sd found => ⟨sd, found, rfl⟩

theorem sameFields_elabProgram (p : Program) : SameFields p (elabProgram p) := by
  intro s sd found
  refine ⟨elabStruct p sd, ?_, rfl⟩
  have lowered : findStruct (elabProgram p) s = (findStruct p s).map (elabStruct p) := by
    simp [findStruct, elabProgram, Function.comp_def, elabStruct]
  rw [lowered, found]; rfl

/-- A slot that the entry of a function drops in the state `s`, given the
slots `ps` it drops: a whole owned or `mut` variable, or a field of a
variable that is destroyed field by field and still holds each of its
fields among `ps`. -/
def EntrySlot (p : Program) (s : State) (ps : List Place) (q : Place) : Prop :=
  (∃ x, q = .var x ∧ Ready x s) ∨
  ∃ x f v sd ds t, q = paramField x f ∧ visible x s = some v ∧ v.ty = .struct sd.name ∧
    findStruct p sd.name = some sd ∧ fieldTy sd f = some t ∧ Fieldwise v ds ∧
    ∀ g, paramField x g ∈ ps → g ∉ ds

theorem visible_access {x : Name} {s : State} {v : VarState} {ds : List Name} (ready : Ready x s)
    (seen : visible x s = some v) (fw : Fieldwise v ds) : False := by
  obtain ⟨t, access, own, found⟩ := ready
  rw [found] at seen
  cases seen
  rcases own with rfl | rfl <;> exact absurd fw.dying (by simp [whole])

theorem visible_moved {s : State} {before after : List VarState} {w : VarState} {x : Name}
    (skip : ∀ a ∈ before, (a.name == x) = false) (named : w.name = x) :
    visible x {s with vars := before ++ w :: after} = some w := by
  have empty : before.find? (·.name == x) = none := List.find?_eq_none.mpr (fun a mem => by simp [skip a mem])
  simp [visible, List.find?_append, empty, named]

/-- The drops of whole owned or `mut` variables and of fields of variables
destroyed field by field, all distinct, pass the checker in any order, and
every variable may still end afterwards when each whole variable among
them is owned. -/
theorem entry_map (p : Program) (sig : FunDecl) (ps : List Place) (s : State)
    (unique : ps.Nodup) (ready : ∀ q ∈ ps, EntrySlot p s ps q) (phase : s.phase ≠ .inst) :
    ∃ t, (checkBlock p sig (ps.map .drop)).run s = .ok ((),t) ∧
      t.phase = s.phase ∧ t.live = s.live ∧ t.events = s.events ∧
      ((∀ x, Place.var x ∈ ps → OwnedReady x s) → EndState s → EndState t) := by
  induction ps generalizing s with
  | nil => exact ⟨s, by simp only [List.map_nil, checkBlock_nil, StateT.run_pure]; rfl,rfl,rfl,rfl,fun _ => id⟩
  | cons q rest ih =>
    obtain ⟨fresh, distinct⟩ := List.nodup_cons.mp unique
    have later (a : Place) (h : a ∈ rest) := ready a (List.mem_cons_of_mem _ h)
    let reset := {s with changes := []}
    have dropFalse (q : Place) : checkStmt p sig (.drop q) = checkDrop p q false := by
      simpa using stmt_drop p sig q false
    rcases ready q List.mem_cons_self with ⟨x, rfl, root⟩ | ⟨x, f, v, sd, ds, t, rfl, seen, typed, found, field, fw, held⟩
    · obtain ⟨mid, step, ph, live, ev, wholeState, kept⟩ := consume p reset x phase root
      have next (a : Place) (h : a ∈ rest) : EntrySlot p mid rest a := by
        rcases later a h with ⟨y, rfl, ty, access, own, vis⟩ | ⟨y, g, w, sd', ds', t', rfl, seen', typed', found', field', fw', held'⟩
        · have diff : x ≠ y := by intro eq; subst y; exact fresh h
          exact .inl ⟨y, rfl, ty, access, own, (kept y diff).trans vis⟩
        · have diff : x ≠ y := by
            intro eq; subst y
            exact visible_access root seen' fw'
          exact .inr ⟨y, g, w, sd', ds', t', rfl, (kept y diff).trans seen', typed', found', field', fw',
            fun g' mem => held' g' (List.mem_cons_of_mem _ mem)⟩
      obtain ⟨t, ok, ph', l', e', safe⟩ := ih mid distinct next (ph ▸ phase)
      refine ⟨t, ?_, ph'.trans ph, l'.trans live, e'.trans ev, fun owned ends => ?_⟩
      · simp only [List.map_cons, checkBlock_cons, StateT.run_bind, StateT.run_modify, pure_bind]
        dsimp only [reset] at step
        rw [dropFalse, step]; exact ok
      · refine safe (fun y mem => ?_) (wholeState (owned x List.mem_cons_self) ends)
        have diff : x ≠ y := by intro eq; subst y; exact fresh mem
        obtain ⟨ty, vis⟩ := owned y (List.mem_cons_of_mem _ mem)
        exact ⟨ty, (kept y diff).trans vis⟩
    · obtain ⟨_, before, after, hv, skip⟩ := List.find?_eq_some_iff_append.mp seen
      have named : v.name = x := by simpa using (List.find?_some seen)
      have skip' : ∀ a ∈ before, a.name ≠ v.name := by
        intro a mem eq; have := skip a mem; simp [eq, named] at this
      have notDropped : f ∉ ds := held f List.mem_cons_self
      have shape : reset = {reset with vars := before ++ v :: after} := by
        simp only [reset]; rw [hv]
      have step := drop_field p reset sd found v ds fw x named typed before after skip' phase f t field notDropped false
      rw [← shape] at step
      let mid := {reset with vars := before ++ movedPart p v [f] :: after}
      have kept (y : Name) (other : x ≠ y) : visible y mid = visible y s :=
        checkDrop_keeps p y (paramField x f) false none (by simpa [splitPlace, splitPlace.indexed] using other) reset () mid step
      have movedSeen : visible x mid = some (movedPart p v [f]) :=
        visible_moved (fun a mem => by simpa using skip a mem) named
      have wholeState (ends : EndState s) : EndState mid := by
        intro w mem
        change w ∈ before ++ movedPart p v [f] :: after at mem
        rcases List.mem_append.mp mem with left | right
        · exact ends w (hv ▸ List.mem_append_left _ left)
        · rcases List.mem_cons.mp right with rfl | rest
          · exact .fieldwise _ _ (fieldwise_moved p v ds fw f notDropped)
          · exact ends w (hv ▸ List.mem_append_right _ (List.mem_cons_of_mem _ rest))
      have next (a : Place) (h : a ∈ rest) : EntrySlot p mid rest a := by
        rcases later a h with ⟨y, rfl, ty, access, own, vis⟩ | ⟨y, g, w, sd', ds', t', rfl, seen', typed', found', field', fw', held'⟩
        · have diff : x ≠ y := by
            intro eq; subst y
            exact visible_access ⟨ty, access, own, vis⟩ seen fw
          exact .inl ⟨y, rfl, ty, access, own, (kept y diff).trans vis⟩
        · by_cases same : x = y
          · subst y
            rw [seen] at seen'
            cases seen'
            have apart : g ≠ f := by intro eq; subst g; exact fresh h
            have before' : f ∉ ds' := held' f List.mem_cons_self
            exact .inr ⟨x, g, movedPart p v [f], sd', f :: ds', t', rfl, movedSeen, typed', found', field',
              fieldwise_moved p v ds' fw' f before', fun g' mem => by
                intro inside
                rcases List.mem_cons.mp inside with rfl | old
                · exact fresh (by simpa using mem)
                · exact held' g' (List.mem_cons_of_mem _ mem) old⟩
          · exact .inr ⟨y, g, w, sd', ds', t', rfl, (kept y same).trans seen', typed', found', field', fw',
              fun g' mem => held' g' (List.mem_cons_of_mem _ mem)⟩
      obtain ⟨t', ok, ph', l', e', safe⟩ := ih mid distinct next phase
      refine ⟨t', ?_, ph', l', e', fun owned ends => safe (fun y mem => ?_) (wholeState ends)⟩
      · simp only [List.map_cons, checkBlock_cons, StateT.run_bind, StateT.run_modify, pure_bind]
        dsimp only [reset] at step
        rw [dropFalse, step]; exact ok
      · have diff : x ≠ y := by
          intro eq; subst y
          exact visible_access (owned x (List.mem_cons_of_mem _ mem)).ready seen fw
        obtain ⟨ty, vis⟩ := owned y (List.mem_cons_of_mem _ mem)
        exact ⟨ty, (kept y diff).trans vis⟩

end MojoGrimoire.Check.FunctionExitPreservation
