import MojoGrimoireProofs.Soundness.ScalarStore
import MojoGrimoireProofs.Soundness.ScalarEval
import MojoGrimoireProofs.Soundness.CallFrame

/-!
Scalar local declarations allocate a new cell and assignments write the
existing one, of a variable that may change; no other cell changes, except that a call on the right side
may add cells and overwrite the scalars of variables passed `mut`, and a
list change there, such as `xs.pop()`, may rewrite the cell of its list
local. Initializing a formerly blank slot skips destruction;
overwriting a complete scalar destroys its former value.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

variable {prog : Program}

/-- Destroying the scalars of a list, one by one, changes nothing. -/
theorem destroyScalars {u : Ty} (prog : Program) (fuel : Nat) (m : Machine) :
    ∀ es : List Value, (∀ w ∈ es, ScalarValue u w) → ReadOnly (es.forM (destroy prog fuel)) m ()
  | [], _ => ReadOnly.pure _ _
  | w :: es, typed => by
    rw [List.forM]
    exact (destroyScalar (typed w (.head _)) prog fuel m).bind
      (destroyScalars prog fuel m es fun x mem => typed x (.tail _ mem))

/-- Destroying a local's value changes nothing, and may exhaust the fuel
or the depth. -/
theorem destroyLocal {t v} (h : LocalValue t v) (prog : Program) (fuel : Nat) (m : Machine) :
    ReadOnly (destroy prog fuel v) m () := by
  cases h with
  | scalar typed => exact destroyScalar typed prog fuel m
  | list _ typed =>
    cases fuel with
    | zero => exact ReadOnly.out _ _
    | succ n => exact (destroyScalars prog n m _ typed).nested 3

/-- The state of a scalar local after its declaration. -/
def scalarLocal (x : Name) (t : Ty) (hasValue : Bool) : VarState :=
  ⟨x, t, .owned, if hasValue then [] else [[]], [], if hasValue then [[]] else [], [], []⟩

/-- A complete initializer satisfies the state a declaration records. -/
theorem ScalarCell.initial {x t w} (value : LocalValue t w) : ScalarCell (scalarLocal x t true) w :=
  .filled (.inl rfl) value (by simp [scalarLocal, initialized])

/-- A declaration without an initializer starts blank. -/
theorem ScalarCell.blank {x t} (ty : LocalTy t) :
    ScalarCell (scalarLocal x t false) .uninit :=
  ⟨.inl rfl, ty, .inl rfl, by simp [scalarLocal, initialized], fun _ => rfl,
    fun owned => absurd rfl owned⟩

/-- An uninitialized local has a blank representation. -/
theorem blankLocal {t : Ty} (ty : LocalTy t) (prog : Program) (fuel : Nat)
    (m : Machine) : ReadOnly (blankOf prog fuel t) m .uninit := by
  cases fuel with
  | zero => exact ReadOnly.out _ _
  | succ n => rcases ty with (rfl | rfl) | ⟨u, rfl, -⟩ <;> exact ReadOnly.pure _ _

/-- Allocation extends the frame and leaves the prior environment as its tail. -/
theorem declareSlot {prog : Program} {m : Machine} {env vars x t init w} (frame : ScalarFrame prog m.store vars env)
    (fresh : ∀ u ∈ vars, u.name ≠ x) (cell : ScalarCell (scalarLocal x t init) w) :
    Executes (do pure ((x, ⟨← alloc w, true, t, false⟩) :: env)) m (fun env' store =>
      env' = (x, scalarBinding m.store.size t) :: env ∧
      ScalarFrame prog store (scalarLocal x t init :: vars) env' ∧ Confined env env' m.store store) := by
  apply (allocRoot w m).bind
  rintro _ state ⟨rfl, slot⟩
  exact Executes.pure ⟨rfl, slot ▸ frame.declare fresh cell, slot ▸ Confined.push w rfl⟩

/-- The frame supplies all variable reads required by an expression
derivation, when every function is safe to call with less fuel. -/
theorem ScalarFrame.eval {prog vars env m e t fuel} (frame : ScalarFrame prog m.store vars env)
    (calls : SafeCalls prog fuel) (typed : ScalarTyped prog vars e t) (value : ValueTy t) :
    ScalarEvaluation prog fuel env m e t :=
  evalScalarTyped typed value fuel m calls frame

/-- A declaration of a variable other than the discard pattern `_` binds
it to a new cell (`declareWith`). -/
theorem execStmt_decl {prog : Program} {n : Nat} {refs : Bool} {env : Env} {x : Name} {t : Ty}
    {init : Option Expr} (named : x ≠ "_") :
    execStmt prog (n + 1) refs env (.decl x t init) =
      nested 1 (declareWith (evalExpr prog n env) (blankOf prog n t) env x t init) := by
  rw [execStmt]
  simp [named]

/-- A declaration from a confined initializer allocates the new local after
any cells its initializer already allocated. It can start blank. -/
theorem execLocalDecl {prog : Program} {env vars m x t init fuel} (named : x ≠ "_")
    (frame : ScalarFrame prog m.store vars env) (fresh : ∀ u ∈ vars, u.name ≠ x) (ty : LocalTy t)
    (value : ∀ e, init = some e → ∀ n ≤ fuel, Executes (evalExpr prog n env e) m
      (fun v store => LocalValue t v ∧ ScalarFrame prog store vars env ∧ Confined env env m.store store)) (refs : Bool) :
    Executes (execStmt prog fuel refs env (.decl x t init)) m (fun env' store =>
      (∃ loc, env' = (x, scalarBinding loc t) :: env) ∧
      ScalarFrame prog store (scalarLocal x t init.isSome :: vars) env' ∧
      Confined env env' m.store store) := by
  cases fuel with
  | zero => exact Executes.out m _
  | succ n =>
    rw [execStmt_decl named]
    unfold declareWith
    have grow (s : Machine) (after : ScalarFrame prog s.store vars env)
        (confined : Confined env env m.store s.store) (v) (cell : ScalarCell (scalarLocal x t init.isSome) v) :
        Executes (do pure ((x, ⟨← alloc v, true, t, false⟩) :: env)) s (fun env' store =>
          (∃ loc, env' = (x, scalarBinding loc t) :: env) ∧
          ScalarFrame prog store (scalarLocal x t init.isSome :: vars) env' ∧
          Confined env env' m.store store) :=
      (declareSlot after fresh cell).weaken fun _ _ ⟨eq, next, allocated⟩ =>
        ⟨⟨_, eq⟩, next, confined.trans allocated⟩
    cases init with
    | none => exact ((blankLocal ty prog n m).bindExec
        (grow m frame (Confined.refl env _) _ (ScalarCell.blank ty))).nested 1
    | some e =>
      apply Executes.nested 1
      apply (value e rfl n (Nat.le_succ n)).bind
      rintro w s ⟨typed, after, confined⟩
      exact grow s after confined w.narrow (ScalarCell.initial typed.narrow)

/-- A declaration of a local may start initialized or blank. An
initializer runs first, gives a value of the local's type, and may
overwrite the store by calling a function; the new cell follows every cell
it leaves. -/
theorem execDecl {prog : Program} {env vars m x t init fuel} (named : x ≠ "_")
    (frame : ScalarFrame prog m.store vars env) (fresh : ∀ u ∈ vars, u.name ≠ x) (ty : LocalTy t)
    (value : ∀ e, init = some e → ∀ n ≤ fuel, Executes (evalExpr prog n env e) m
      (fun v store => LocalValue t v ∧ Overwrites env m.store store)) (refs : Bool) :
    Executes (execStmt prog fuel refs env (.decl x t init)) m (fun env' store =>
      (∃ loc, env' = (x, scalarBinding loc t) :: env) ∧
      ScalarFrame prog store (scalarLocal x t init.isSome :: vars) env' ∧
      Confined env env' m.store store) := by
  apply execLocalDecl named frame fresh ty _ refs
  intro e equal n enough
  exact (value e equal n enough).weaken fun _ _ ⟨typed, grown⟩ =>
    ⟨typed, frame.overwrite grown, Confined.ofOverwrites grown⟩

/-- The target of a scalar variable assignment is located after evaluating
its right side, which may call a function; locating it changes nothing. -/
theorem assignVariable {prog : Program} {env m x loc e} {v : VarState} {q : Value → Array Value → Prop}
    {ret} (name : env.lookup x = some (varBinding loc v)) (fuel : Nat)
    (value : Executes (evalExpr prog fuel env e) m q ret) :
    Executes (assignTo prog env (placeRef prog fuel env) (evalOperand prog fuel env)
      (loadOperand prog fuel env) (evalExpr prog fuel env) (.var x) e) m
      (fun p store => q p.1 store ∧ p.2 = ⟨loc, []⟩) ret := by
  simp only [assignTo, splitPlace, name, varBinding, Bool.false_eq_true, ite_false, Interp.intElem,
    fixIndices, locatedDrops_self, pure_bind]
  apply value.bind
  intro w s hw
  exact (readVariableRef name prog fuel s).bindExec (Executes.pure ⟨hw, rfl⟩)

/-- A nonempty scalar slot holds a complete value, including after a
join where it might have been blank on another path. -/
theorem ScalarCell.nonempty {v w} (cell : ScalarCell v w) (present : w.empty ≠ true) :
    LocalValue v.ty w := by
  rcases cell.fits with rfl | hv
  · exact (present rfl).elim
  · exact hv

/-- Writing a local root after evaluating an initializer that preserves the
frame also preserves the frame with the destination initialized. The
initializer's confined changes can include a different list local. -/
theorem execLocalAssign {prog : Program} {env vars m e fuel} {old new : VarState}
    (frame : ScalarFrame prog m.store vars env) (member : old ∈ vars)
    (name : new.name = old.name) (type : new.ty = old.ty) (access : new.access = old.access)
    (writable : old.access = .owned ∨ old.access = .mutable)
    (notStruct : ∀ S, old.ty ≠ .struct S) (newCell : ∀ w, LocalValue old.ty w → ScalarCell new w) (refs : Bool)
    (value : ∀ n < fuel, Executes (evalExpr prog n env e) m (fun w store =>
      LocalValue old.ty w ∧ ScalarFrame prog store vars env ∧ Confined env env m.store store)) :
    Executes (execStmt prog fuel refs env (.assign (.var old.name) e)) m (fun env' store =>
      env' = env ∧ ScalarFrame prog store (setVar.go new vars) env' ∧ Confined env env m.store store) := by
  cases fuel with
  | zero => exact Executes.out m _
  | succ n =>
    have scalarAccess : ScalarAccess old.access := by rcases writable with h | h <;> simp [ScalarAccess, h]
    obtain ⟨loc, -, binding, -, -⟩ := frame.lookupLocal member scalarAccess notStruct
    have lookup : env.lookup new.name = some (varBinding loc new) := by
      simpa [name, varBinding, type, access] using binding
    apply Executes.nested 1
    apply (assignVariable binding n (value n (Nat.lt_succ_self n))).bind
    rintro ⟨w, r⟩ s ⟨⟨hw, afterEval, confined⟩, rfl⟩
    obtain ⟨loc', prior, binding', slot, cell⟩ := afterEval.lookupLocal member scalarAccess notStruct
    rw [binding] at binding'
    cases binding'
    apply (inspectRoot slot).bindExec
    apply (writeRoot slot w.narrow).bind
    intro _ state stored
    have named : ∃ b ∈ env, b.2.ref.loc = loc := ⟨_, lookup_mem binding, rfl⟩
    have ready : Executes (pure env) state (fun env' store =>
        env' = env ∧ ScalarFrame prog store (setVar.go new vars) env' ∧ Confined env env m.store store) :=
      Executes.pure ⟨rfl, stored ▸ afterEval.writeVar member name type access
        (by rcases writable with h | h <;> rw [h] <;> nofun) lookup (newCell w.narrow hw.narrow),
        confined.trans (stored ▸ Confined.set w.narrow named fun s fs eq => by
          rw [slot] at eq
          exact cell.notStruct s fs (Option.some.inj eq))⟩
    by_cases empty : prior.empty = true
    · simpa only [empty, ite_true] using ready
    · simp only [empty]
      exact (destroyLocal (cell.nonempty empty) prog n state).bindExec ready

/-- Updating an existing scalar, a local or a parameter, keeps the bindings
and changes only the target's store cell and the corresponding checker
variable, after the right side, which may call a function. -/
theorem execScalarAssign {prog : Program} {env vars m e fuel} {old new : VarState}
    (frame : ScalarFrame prog m.store vars env) (member : old ∈ vars)
    (name : new.name = old.name) (type : new.ty = old.ty) (access : new.access = old.access)
    (writable : old.access = .owned ∨ old.access = .mutable) (typed : ScalarTyped prog vars e old.ty) (value : ValueTy old.ty)
    (newCell : ∀ w, ScalarValue old.ty w → ScalarCell new w) (refs : Bool)
    (calls : SafeCalls prog fuel) :
    Executes (execStmt prog fuel refs env (.assign (.var old.name) e)) m (fun env' store =>
      env' = env ∧ ScalarFrame prog store (setVar.go new vars) env' ∧ Confined env env m.store store) := by
  have notStruct : ∀ S, old.ty ≠ .struct S := fun S h => by
    rcases value with t | t | t <;> rw [t] at h <;> cases h
  obtain ⟨_, _, _, _, cell⟩ :=
    frame.lookupLocal member (by rcases writable with h | h <;> simp [ScalarAccess, h]) notStruct
  have scalar := value.local cell.ty
  apply execLocalAssign frame member name type access writable notStruct (fun w typed => newCell w (typed.toScalar scalar)) refs
  intro n enough
  apply (frame.eval (calls.mono (Nat.le_of_lt enough)) typed value).value.weaken
  rintro _ _ ⟨valued, grown⟩
  exact ⟨.scalar (valued.scalar scalar), frame.overwrite grown, Confined.ofOverwrites grown⟩

end MojoGrimoire.Soundness
