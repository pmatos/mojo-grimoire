import MojoGrimoire.Check.InstTemps
import MojoGrimoire.Check.Quick.Declarations

/-!
The drops at the end of one instantiation site (#2484, #305). A long initializer
can end many whole variables. Record their destructor calls in order, and
apply the updates to the innermost bindings in one walk of the prefix
that contains them. Keep the rest of the scope shared.
A field, alias, missing name or other unsupported site keeps the full
ordinary walk, starting from the same state.
-/

namespace MojoGrimoire.Check.LocalDrops

open MojoGrimoire.Core

abbrev Updates := Std.HashMap Name VarState

def edited (t : Updates) (v : VarState) : VarState :=
  { (t[v.name]?).getD v with name := v.name }

/-- Erase a replacement after its first use, leaving any shadowed
binding alone. -/
def applyEdits (t : Updates) : List VarState → List VarState
  | [] => []
  | v :: vs => edited t v :: applyEdits (t.erase v.name) vs

theorem applyEdits_congr (vs : List VarState) (t u : Updates)
    (h : ∀ x : Name, t[x]? = u[x]?) : applyEdits t vs = applyEdits u vs := by
  induction vs generalizing t u with
  | nil => rfl
  | cons v vs ih =>
    rw [applyEdits, applyEdits, show edited t v = edited u v by simp only [edited, h]]
    exact congrArg (edited u v :: ·) (ih _ _ fun x => by simp only [Std.HashMap.getElem?_erase, h])

theorem applyEdits_nil (vs : List VarState) : applyEdits ∅ vs = vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    rw [applyEdits, applyEdits_congr vs _ ∅ (by intro x; simp), ih]
    simp [edited]

theorem applyEdits_find (vs : List VarState) (t : Updates) (x : Name) :
    (applyEdits t vs).find? (·.name == x) = (vs.find? (·.name == x)).map (edited t) := by
  induction vs generalizing t with
  | nil => rfl
  | cons v vs ih =>
    have name : (edited t v).name = v.name := rfl
    rw [applyEdits, List.find?_cons, name, List.find?_cons]
    split
    · rfl
    · next ne =>
      rw [ih]
      cases h : vs.find? (·.name == x) with
      | none => rfl
      | some w =>
        have hw := List.find?_some (p := fun v : VarState => v.name == x) h
        have wx : w.name = x := eq_of_beq hw
        simp only [Option.map_some, edited, Std.HashMap.getElem?_erase, wx, ne,
          Bool.false_eq_true, ↓reduceIte]

theorem applyEdits_insert (vs : List VarState) (t : Updates) (w : VarState) :
    applyEdits (t.insert w.name w) vs = setVar.go w (applyEdits t vs) := by
  induction vs generalizing t with
  | nil => rfl
  | cons v vs ih =>
    have name : (edited t v).name = v.name := rfl
    rw [applyEdits, applyEdits, setVar.go, name]
    by_cases same : v.name = w.name
    · rw [ite_eq_left (by simp [same])]
      have head : edited (t.insert w.name w) v = w := by simp [edited, same]
      rw [head]
      refine congrArg (w :: ·) (applyEdits_congr vs _ _ fun x => ?_)
      simp only [Std.HashMap.getElem?_erase, Std.HashMap.getElem?_insert, same]
      split <;> rfl
    · rw [ite_eq_right (by simp [same])]
      have head : edited (t.insert w.name w) v = edited t v := by
        simp [edited, Std.HashMap.getElem?_insert, Ne.symm same]
      rw [head, ← ih]
      refine congrArg (edited t v :: ·) (applyEdits_congr vs _ _ fun x => ?_)
      by_cases h : v.name = x
      · subst x; simp [Ne.symm same]
      · simp [Std.HashMap.getElem?_erase, Std.HashMap.getElem?_insert, h]

/-- The state of an owner after a move from its root. -/
def moved (prog : Program) (v : VarState) : VarState :=
  { v with uninit := uninitialize v.uninit [], moved := [] :: v.moved,
           held := initPart prog v.held v.ty [], touched := touchedAfterMove v [],
           pieces := v.pieces.filter (!([] : Path).isPrefixOf ·) }

def record (prog : Program) (v : VarState) (s : State) : State :=
  match destructorOf prog v.ty with
  | some d => { s with events := .call d :: s.events }
  | none => s

/-- At instantiation a strict drop of an owned variable records its call
and moves the root. Initialization and part-end errors belong to flow. -/
private theorem dropOwned (prog : Program) (fd : FunDecl) (s : State) (x : Name) (v : VarState)
    (inst : s.phase = .inst) (found : s.vars.find? (·.name == x) = some v)
    (own : v.access = .owned) :
    checkSimple prog fd (.drop (.var x)) s = .ok ((), { record prog v s with
      vars := setVar.go (moved prog v) s.vars }) := by
  have look : lookup x s = .ok (v, s) := by
    simp only [lookup, findVar, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
      pure, StateT.pure, Except.pure, Except.bind, found]
  have ty : placeTy prog (.var x) s = .ok (v.ty, s) := by
    simp only [placeTy, bind, StateT.bind, look, Except.bind]
    rfl
  have call : dropCall prog (.var x) s = .ok ((), record prog v s) := by
    have active : (s.phase == .inst) = true := by rw [inst]; rfl
    simp only [dropCall, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
      Except.pure, Except.bind, active, ty, ↓reduceIte]
    cases h : destructorOf prog v.ty with
    | none => rw [record, h]; rfl
    | some d =>
      rw [record, h]
      simp only [instRecord, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
        pure, Except.pure, Except.bind, active, ↓reduceIte]
      rfl
  have vars : (record prog v s).vars = s.vars := by unfold record; split <;> rfl
  have phase : (record prog v s).phase = .inst := by unfold record; split <;> exact inst
  have read : lookup x (record prog v s) = .ok (v, record prog v s) := by
    simp only [lookup, findVar, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
      pure, StateT.pure, Except.pure, Except.bind, vars, found]
  have flow (k : Stage) (act : CheckM Unit) :
      flowCheckAt k act (record prog v s) = .ok ((), record prog v s) := by
    simp [flowCheckAt, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
      Except.pure, Except.bind, phase, show (Phase.inst == .flow) = false from rfl]
    rfl
  have endOk : checkDropEnd prog v [] false (record prog v s) = .ok ((), record prog v s) := by
    unfold checkDropEnd
    split
    · rfl
    · unfold checkPartEnd; split
      · exact flow _ _
      · rfl
  have uninit : flowThrow (.uninitializedUse (.var x)) (record prog v s) =
      .ok ((), record prog v s) := flow _ _
  have put (w : VarState) : setVar w (record prog v s) =
      .ok ((), { record prog v s with vars := setVar.go w s.vars }) := by
    change Except.ok ((), { record prog v s with vars := setVar.go w (record prog v s).vars }) = _
    rw [vars]
  have noAlias : noOwnOrigin (.var x) (record prog v s) = .ok (false, record prog v s) := by
    simp only [noOwnOrigin, Bool.false_eq_true, ↓reduceIte, splitPlace, splitPlace.indexed,
      bind, StateT.bind, read, Except.bind, own]
    rfl
  have place : placeTy prog (.var x) (record prog v s) = .ok (v.ty, record prog v s) := by
    simp only [placeTy, bind, StateT.bind, read, Except.bind]
    rfl
  rw [checkSimple, checkDrop_steps]
  have death : checkDeath prog v [] (record prog v s) = .ok ((), record prog v s) :=
    flow _ _
  cases he : endsAnyway v [] || initialized v.uninit [] <;>
    simp only [bind, StateT.bind, call, Except.bind, splitPlace, splitPlace.indexed, death,
      read, own, place, noAlias, endOk, markMoved, show Access.owned.canEnd = true from rfl,
      he, uninit, Bool.false_or, Bool.true_and, Bool.false_and, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
      put, get, getThe, MonadStateOf.get, StateT.get, pure, Except.pure, moved] <;> rfl

/-- The state after applying all replacements so far. Only the end of
the site needs the concrete list. -/
def view (scope : Probe.Locals) (t : Updates) (s : State) : State :=
  { s with vars := applyEdits t scope.vars }

def walk (prog : Program) (scope : Probe.Locals) (t : Updates) (s : State) :
    List Stmt → Option State
  | [] => some (view scope t s)
  | .drop (.var x) :: ss =>
    match scope.table[x]? with
    | none => none
    | some v =>
      let w := edited t v
      if w.access matches .owned then
        walk prog scope (t.insert w.name (moved prog w)) (record prog w s) ss
      else none
  | _ => none

private theorem temps_drop (prog : Program) (fd : FunDecl) (p : Place) :
    instStmtTemps prog fd (.drop p) = pure () := rfl

/-- The ordinary site, also used to restart a failed batch. -/
def original (prog : Program) (fd : FunDecl) (ss : List Stmt) : CheckM Unit := do
  for site in ss do
    checkSimple prog fd site
    instStmtTemps prog fd site

theorem original_cons (prog : Program) (fd : FunDecl) (a : Stmt) (ss : List Stmt) :
    original prog fd (a :: ss) = (do
      checkSimple prog fd a
      instStmtTemps prog fd a
      original prog fd ss) := by
  simp only [original, List.forIn_cons, bind_assoc, pure_bind]

/-- A successful lookup in the prefix also bounds the ordinary update. -/
private theorem setVar_append (w v : VarState) (x : Name) (vs rest : List VarState)
    (found : vs.find? (·.name == x) = some v) (name : w.name = x) :
    setVar.go w (vs ++ rest) = setVar.go w vs ++ rest := by
  induction vs with
  | nil => simp at found
  | cons a vs ih =>
    by_cases same : a.name = x
    · simp [setVar.go, name, same]
    · simp [same] at found
      simp [setVar.go, name, same, ih found]

def extend (rest : List VarState) (s : State) : State :=
  { s with vars := s.vars ++ rest }

private theorem advance (prog : Program) (fd : FunDecl) (scope : Probe.Locals) (t : Updates)
    (rest : List VarState)
    (s : State) (x : Name) (v : VarState) (inst : s.phase = .inst)
    (found : scope.table[x]? = some v) (own : (edited t v).access = .owned) :
    checkSimple prog fd (.drop (.var x)) (extend rest (view scope t s)) =
      .ok ((), extend rest (view scope (t.insert (edited t v).name (moved prog (edited t v)))
        (record prog (edited t v) s))) := by
  have lookup : (view scope t s).vars.find? (·.name == x) = some (edited t v) := by
    rw [scope.correct, firstNamed_eq] at found
    simp only [view, applyEdits_find, found, Option.map_some]
  have full : (extend rest (view scope t s)).vars.find? (·.name == x) = some (edited t v) := by
    simp only [extend, List.find?_append, lookup, Option.some_or]
  have name : (edited t v).name = x :=
    eq_of_beq (List.find?_some (p := fun a : VarState => a.name == x) lookup)
  have put := setVar_append (moved prog (edited t v)) _ x _ rest lookup name
  rw [dropOwned prog fd (extend rest (view scope t s)) x _ inst full own]
  simp only [extend, put]
  unfold view
  rw [show (edited t v).name = (moved prog (edited t v)).name from rfl, applyEdits_insert]
  unfold record
  split <;> rfl

/-- A successful batch proves its own coverage. Every lookup succeeded
in the prefix, so even a suffix that binds the same names is untouched. -/
theorem walk_eq_append (prog : Program) (fd : FunDecl) (scope : Probe.Locals) (t : Updates)
    (rest : List VarState)
    (s out : State) (ss : List Stmt) (inst : s.phase = .inst) (ok : walk prog scope t s ss = some out) :
    original prog fd ss (extend rest (view scope t s)) = .ok ((), extend rest out) := by
  induction ss generalizing t s with
  | nil =>
    rw [walk, Option.some.injEq] at ok
    subst out
    simp only [original, List.forIn_nil, pure_bind]
    rfl
  | cons a ss ih =>
    cases a with
    | drop p =>
      cases p with
      | var x =>
        rw [walk] at ok
        cases found : scope.table[x]? with
        | none => simp [found] at ok
        | some v =>
          simp only [found] at ok
          have own : (edited t v).access = .owned := by
            cases h : (edited t v).access <;> first | rfl | simp [h] at ok
          simp only [own, ite_true] at ok
          have phase : (record prog (edited t v) s).phase = .inst := by
            unfold record; split <;> exact inst
          rw [original_cons]
          simp only [bind, StateT.bind, advance prog fd scope t rest s x v inst found own,
            Except.bind, temps_drop, pure, StateT.pure, Except.pure]
          exact ih _ _ phase ok
      | _ => simp [walk] at ok
    | _ => simp [walk] at ok

theorem walk_eq (prog : Program) (fd : FunDecl) (scope : Probe.Locals) (t : Updates)
    (s out : State) (ss : List Stmt) (inst : s.phase = .inst) (ok : walk prog scope t s ss = some out) :
    original prog fd ss (view scope t s) = .ok ((), out) := by
  simpa only [extend, List.append_nil] using walk_eq_append prog fd scope t [] s out ss inst ok

/-- Reject unsupported syntax before looking at the scope. Repetitions
need only one binding, but the walk still processes every occurrence. -/
def required (names : Std.HashSet Name) : List Stmt → Option (Std.HashSet Name)
  | [] => some names
  | .drop (.var x) :: ss => required (names.insert x) ss
  | _ => none

/-- Stop at the first binding of the last outstanding name. -/
def cutScope (names : Std.HashSet Name) (acc vs : List VarState) : List VarState × List VarState :=
  if names.isEmpty then (acc.reverse, vs)
  else match vs with
    | [] => (acc.reverse, [])
    | v :: tail => cutScope (names.erase v.name) (v :: acc) tail

theorem cutScope_join (names : Std.HashSet Name) (acc vs : List VarState) :
    (cutScope names acc vs).1 ++ (cutScope names acc vs).2 = acc.reverse ++ vs := by
  induction vs generalizing names acc with
  | nil => rw [cutScope]; split <;> rfl
  | cons v vs ih =>
    rw [cutScope]
    split
    · rfl
    · simp only [ih, List.reverse_cons, List.append_assoc, List.singleton_append]

def batch (prog : Program) (s : State) (ss : List Stmt) : Option State :=
  match required ∅ ss with
  | none => none
  | some names =>
    let parts := cutScope names [] s.vars
    (walk prog (.of parts.1) ∅ s ss).map (extend parts.2)

theorem batch_eq (prog : Program) (fd : FunDecl) (s out : State) (ss : List Stmt)
    (inst : s.phase = .inst) (ok : batch prog s ss = some out) :
    original prog fd ss s = .ok ((), out) := by
  unfold batch at ok
  cases h : required ∅ ss with
  | none => simp [h] at ok
  | some names =>
    let parts := cutScope names [] s.vars
    have join : parts.1 ++ parts.2 = s.vars := by
      simpa only [List.reverse_nil, List.nil_append] using cutScope_join names [] s.vars
    rw [h] at ok
    change (walk prog (.of parts.1) ∅ s ss).map (extend parts.2) = some out at ok
    cases run : walk prog (.of parts.1) ∅ s ss with
    | none => simp [run] at ok
    | some result =>
      rw [run, Option.map_some, Option.some.injEq] at ok
      have eq := walk_eq_append prog fd (.of parts.1) ∅ parts.2 s result ss inst run
      rw [ok] at eq
      simpa only [extend, view, Probe.Locals.of, applyEdits_nil, join] using eq

/-- As in `tableFor`, leave short searches alone. On a miss, the
ordinary check starts from the original state, with no events replayed. -/
def tail (prog : Program) (fd : FunDecl) (ss : List Stmt) : CheckM Unit := fun s =>
  if (s.phase matches .inst) && ss.length > 8 then
    match batch prog s ss with
    | some out => .ok ((), out)
    | none => original prog fd ss s
  else original prog fd ss s

theorem tail_eq (prog : Program) (fd : FunDecl) (ss : List Stmt) :
    tail prog fd ss = original prog fd ss := by
  funext s
  unfold tail
  by_cases inst : s.phase = .inst
  · simp only [inst, Bool.true_and]
    split
    · cases ok : batch prog s ss with
      | none => rfl
      | some out => exact (batch_eq prog fd s out ss inst ok).symm
    · rfl
  · cases hp : s.phase <;> first | exact False.elim (inst hp) | rfl

/-- Conditions have only drops after the test. No drop introduces an
unnamed temporary, so the same batch implements their simpler walk. -/
theorem tail_drops_eq (prog : Program) (fd : FunDecl) (ps : List Place) :
    tail prog fd (ps.map .drop) = (ps.map .drop).forM (checkSimple prog fd) := by
  rw [tail_eq]
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.map_cons, original_cons, temps_drop, pure_bind, ih]
    rfl

/-- The leading statement can change the scope or end in error. Index
only after it and its temporary destructors have completed. -/
def sites (prog : Program) (fd : FunDecl) (first : Stmt → CheckM Unit) :
    List Stmt → CheckM Unit
  | [] => pure ()
  | a :: ss => do
    first a
    instStmtTemps prog fd a
    tail prog fd ss

theorem sites_eq (prog : Program) (fd : FunDecl) (ss : List Stmt) :
    sites prog fd (checkSimple prog fd) ss = original prog fd ss := by
  cases ss with
  | nil => simp only [sites, original, List.forIn_nil, pure_bind]
  | cons a ss => rw [sites, tail_eq, original_cons]

end MojoGrimoire.Check.LocalDrops
