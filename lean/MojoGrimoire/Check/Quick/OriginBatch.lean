import MojoGrimoire.Check.LocationProbe

/-!
Shared origins for a tree of calls (#305). A batch is a difference list.
Passing a whole origin on preserves the order and multiplicities of the
places. Two bits record whether the batch is empty and whether every root
is readable in one scope. Neither composition nor testing either bit forces
the list. Projecting parts that may change the places uses the ordinary rule.
-/

namespace MojoGrimoire.Check.Probe

open MojoGrimoire.Core

/-- One table per tree, forced only when the tree requests a name. -/
structure Names where
  vars : List VarState
  find : Name → Option VarState
  correct : find = fun x => vars.find? (·.name == x)

def Names.of (vars : List VarState) : Names :=
  let table := Thunk.mk fun _ => firstNamed VarState.name vars
  ⟨vars, fun x => table.get[x]?, by
    funext x
    dsimp only [table, Thunk.get]
    exact firstNamed_eq VarState.name vars x⟩

/-- A flat call has no descendant that could reuse the table. In particular,
a block of many initializers should not rebuild it at each declaration. -/
def Names.tree (vars : List VarState) (e : Expr) : Names :=
  let nested : Expr → Bool
    | .call .. | .binary .. | .unary .. => true
    | _ => false
  let share := match e with
    | .call _ es => es.any nested
    | .binary _ a b => nested a || nested b
    | .unary _ a => nested a
    | _ => false
  if share then .of vars else ⟨vars, fun x => vars.find? (·.name == x), rfl⟩

def Names.lookup (ns : Names) (x : Name) : CheckM (Option VarState) := fun s =>
  if @decide _ (compareVars ns.vars s.vars) then .ok (ns.find x, s) else findVar x s

theorem Names.lookup_eq (ns : Names) : ns.lookup = findVar := by
  funext x s
  unfold lookup
  split
  · rename_i h
    rw [ns.correct, of_decide_eq_true h]
    rfl
  · rfl

def Names.whole (ns : Names) (p : Place) : Bool :=
  (ns.find (splitPlace p).1).any readsWhole

structure Batch (ns : Names) where
  emit : List Place → List Place
  append : ∀ ps, emit ps = emit [] ++ ps
  empty : Bool
  empty_iff : empty = true ↔ emit [] = []
  whole : Bool
  valid : whole = (emit []).all ns.whole

variable {ns : Names}

def Batch.list (b : Batch ns) := b.emit []

def batch (ns : Names) (ps : List Place) : Batch ns :=
  ⟨(ps ++ ·), by simp, ps.isEmpty, by simp, ps.all ns.whole, by simp⟩

theorem list_batch (ns : Names) (ps : List Place) : (batch ns ps).list = ps := List.append_nil _

/-- Only compose emitters that both contribute places. A mutable argument
can force the result at every level of a chain through a single origin. -/
def Batch.join (a b : Batch ns) : Batch ns :=
  if h : a.empty then b else if b.empty then a else
  ⟨fun ps => a.emit (b.emit ps), by
    intro ps
    rw [a.append, b.append ps, a.append (b.emit []), List.append_assoc],
    false, by rw [a.append (b.emit []), List.append_eq_nil_iff, ← a.empty_iff]; simp [h],
    a.whole && b.whole, by rw [a.valid, b.valid, a.append (b.emit []), List.all_append]⟩

theorem Batch.join_list (a b : Batch ns) : (a.join b).list = a.list ++ b.list := by
  unfold join
  split
  · next h => simp [list, a.empty_iff.mp h]
  · split
    · next h => simp [list, b.empty_iff.mp h]
    · exact a.append (b.emit [])

/-- A single unprojected part selects each place exactly once. -/
def unchangedParts (os : List OriginPart) (x : Name) : Bool :=
  ((os.filter (·.root == x)).eraseDups.map (·.steps)) == [[]]

theorem named_unchanged {os : List OriginPart} {x : Name} (h : unchangedParts os x)
    (ps : List Place) : namedParts os x ps = ps := by
  unfold unchangedParts at h
  unfold namedParts
  generalize (os.filter (·.root == x)).eraseDups = parts at *
  have eq := eq_of_beq h
  cases parts with
  | nil => contradiction
  | cons p rest =>
    simp only [List.map_cons, List.cons.injEq, List.map_eq_nil_iff] at eq
    simp [eq.1, eq.2, OriginPart.below]

def Batch.parts (b : Batch ns) (os : List OriginPart) (x : Name) : Batch ns :=
  if unchangedParts os x then b else batch ns (namedParts os x b.list)

theorem Batch.parts_list (b : Batch ns) (os : List OriginPart) (x : Name) :
    (b.parts os x).list = namedParts os x b.list := by
  unfold parts
  split
  · exact (named_unchanged ‹_› _).symm
  · exact list_batch _ _

abbrev LocatedBatch (ns : Names) := Option (Batch ns × Bool)
abbrev Stamp (ns : Names) := Batch ns × Nat
abbrev Stamps (ns : Names) := List (Stamp ns)

def expand : LocatedBatch ns → Result
  | some (b, m) => some (b.list, m)
  | none => none

def pack (ns : Names) : Result → LocatedBatch ns
  | some (ps, m) => some (batch ns ps, m)
  | none => none

theorem expand_pack (ns : Names) (r : Result) : expand (pack ns r) = r := by
  rcases r with _ | ⟨_,_⟩ <;> simp [expand, pack, list_batch]

def unpack (l : Stamp ns) := (l.1.list, l.2)

def unpackAll (ls : Stamps ns) := ls.map unpack

/-- Project the result of a check, leaving errors and state intact. -/
def project {α β : Type} (f : α → β) (x : CheckM α) : CheckM β := do pure (f (← x))

theorem project_id {α β : Type} (f : α → β) (g : β → α) (h : ∀ x, f (g x) = x) (x : CheckM β) :
    project f (project g x) = x := by
  simp only [project, bind_assoc, pure_bind, h, bind_pure]

/-- The result is a field, computed while building the node. Returning a
function directly would evaluate the whole subtree at each use. -/
structure Saved (ns : Names) where
  vars : List VarState
  strict : Bool
  value : LocatedBatch ns
  fallback : Bool → CheckM (LocatedBatch ns)

def saved (s : State) (x : Bool → CheckM (LocatedBatch ns)) : Saved ns :=
  ⟨s.vars, s.strictOrigins, ((x s.strictOrigins).run s).toOption.bind Prod.fst, x⟩

def Saved.read (v : Saved ns) (b : Bool) : CheckM (LocatedBatch ns) := fun t =>
  if b == v.strict && @decide _ (compareVars v.vars t.vars) then .ok (v.value,t)
  else (v.fallback b).run t

theorem saved_eq (s : State) (x : Bool → CheckM (LocatedBatch ns)) (prog : Program) (e : Expr)
    (h : ∀ b, project expand (x b) = locOfAs prog b e passedMutable) (b : Bool) :
    project expand ((saved s x).read b) = locOfAs prog b e passedMutable := by
  have eq : project expand ((saved s x).read b) = (memo s (fun b => project expand (x b))).read b := by
    funext t
    unfold Saved.read saved memo Snapshot.read
    simp only [project, StateT.run, bind, StateT.bind]
    split
    · cases x s.strictOrigins s <;> rfl
    · rfl
  simpa only [h, memo_loc] using eq

def stillWhole (ls : Stamps ns) (s : State) : Bool :=
  @decide _ (compareVars ns.vars s.vars) &&
    ls.all fun l => s.changes.length ≤ l.2 && l.1.whole

theorem stillWhole_valid (ls : Stamps ns) (s : State) (h : stillWhole ls s) :
    nothingChanged (fun x => s.vars.find? (·.name == x)) s.changes.length (unpackAll ls) := by
  obtain ⟨same, ok⟩ := Bool.and_eq_true_iff.mp h
  simp only [nothingChanged, unpackAll, List.all_map, Function.comp_def, unpack]
  have wh : ns.whole = fun p => (s.vars.find? (·.name == (splitPlace p).1)).any readsWhole := by
    funext p
    rw [Names.whole, ns.correct, of_decide_eq_true same]
  refine List.all_eq_true.mpr fun l hl => ?_
  have good := List.all_eq_true.mp ok l hl
  rw [l.1.valid, wh] at good
  exact good

def recheck (prog : Program) (es : List Expr) (ls : Stamps ns) : CheckM Unit := fun s =>
  if stillWhole ls s then recheckLiterals prog es (ls.map (·.2)) s
  else recheckArgs prog es (unpackAll ls) s

theorem recheck_eq (prog : Program) (es : List Expr) (ls : Stamps ns) :
    recheck prog es ls = recheckArgs prog es (unpackAll ls) := by
  funext s
  unfold recheck
  split
  · rename_i h
    simp only [recheckArgs, bind, StateT.bind,
      recheckLocs_nothingChanged prog _ s (stillWhole_valid ls s h), Except.bind]
    simp only [unpackAll, List.map_map, Function.comp_def, unpack]
  · rfl

/-- Only mutable parameters may read their arguments again on write-back. -/
def writeBack (prog : Program) (ps : List Param) (es : List Expr) (ls : Stamps ns) : CheckM Unit :=
  if ps.any (·.conv == .mutable) then recheckIntElemArgs prog ps es (unpackAll ls) else pure ()

theorem writeBack_eq (prog : Program) (ps : List Param) (es : List Expr) (ls : Stamps ns) :
    writeBack prog ps es ls = recheckIntElemArgs prog ps es (unpackAll ls) := by
  unfold writeBack
  split
  · rfl
  · rename_i h
    generalize unpackAll ls = ms
    induction ps generalizing es ms with
    | nil => rfl
    | cons p ps ih =>
      simp only [List.any_cons, Bool.or_eq_true, not_or] at h
      cases es with
      | nil => rfl
      | cons e es =>
        cases ms with
        | nil => rfl
        | cons m ms =>
          rw [recheckIntElemArgs, ite_eq_right h.1]
          exact ih es h.2 ms

end MojoGrimoire.Check.Probe
