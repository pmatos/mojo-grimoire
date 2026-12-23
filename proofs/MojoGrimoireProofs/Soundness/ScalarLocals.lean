import MojoGrimoireProofs.Soundness.ScalarStore
import MojoGrimoireProofs.Soundness.ScalarEval
import MojoGrimoireProofs.Soundness.CallFrame
import MojoGrimoireProofs.Soundness.PlainValue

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
theorem destroyScalars {u : Ty} (prog : Program) (fuel : Nat) (m : Machine) (es : Storage Value)
    (typed : ∀ w ∈ es.toList, ScalarValue u w) : ReadOnly (es.forM (destroy prog fuel)) m () := by
  obtain ⟨steps, whole, done, next⟩ := forM_steps es.length fun i _ => destroy prog fuel (es.elem i)
  have all : ∀ k (le : k ≤ es.length), ReadOnly (steps k le) m () := by
    intro k
    induction k with
    | zero => intro _; rw [done]; exact ReadOnly.pure _ _
    | succ k ih =>
      intro lt
      rw [next k lt]
      refine (destroyScalar (typed (es.elem (es.length - k - 1)) ?_) prog fuel m).bind (ih (Nat.le_of_lt lt))
      rw [Storage.toList_eq]
      exact List.mem_map.mpr ⟨_, List.mem_range.mpr (by omega), rfl⟩
  unfold Storage.forM
  rw [whole]
  exact all _ _

/-- Destroying a local's value changes nothing, and may exhaust the fuel
or the depth. -/
theorem destroyLocal {t v} (h : LocalValue t v) (prog : Program) (fuel : Nat) (m : Machine) :
    ReadOnly (destroy prog fuel v) m () := by
  cases h with
  | scalar typed => exact destroyScalar typed prog fuel m
  | list elem counted typed =>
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
    Executes (do pure ((x, ⟨← alloc w, true, t, false, none⟩) :: env)) m (fun env' store =>
      env' = (x, scalarBinding m.store.size t) :: env ∧
      ScalarFrame prog store (scalarLocal x t init :: vars) env' ∧ Confined env env' m.store store) := by
  apply (allocRoot w m).bind
  rintro _ state ⟨rfl, slot⟩
  exact Executes.pure ⟨rfl, slot ▸ frame.declare fresh cell, slot ▸ Confined.push w rfl⟩

/-- A declaration of a variable other than the discard pattern `_` binds
it to a new cell (`declareWith`). -/
theorem execStmt_decl {prog : Program} {n : Nat} {refs : Bool} {env : Env} {x : Name} {t : Ty}
    {init : Option Expr} (named : x ≠ "_") (plain : ∀ e, init = some e → PlainValue e) :
    execStmt prog (n + 1) refs env (.decl x t init) =
      nested 1 (declareWith (fun e => do movedFrom prog n (evaluators prog n env) e (← evalExpr prog n env e true))
        (blankOf prog n t) env x t init) := by
  have made : (Stmt.decl x t init).unmade? = none := by
    cases init with
    | none => rfl
    | some e => exact (plain e rfl).decl x t
  rw [execStmt, made]
  simp [named]

/-- An assignment of a value that the program writes evaluates it and
stores it. -/
theorem execStmt_assign {prog : Program} {n : Nat} {refs : Bool} {env : Env} {p : Place} {e : Expr} (plain : PlainValue e) :
    execStmt prog (n + 1) refs env (.assign p e) =
      nested 1 (assignTo prog env (placeRef prog n env) (evalOperand prog n env) (loadOperand prog n env)
        (evalExpr prog n env) (evalExpr prog n env · true) (loadGetter prog n env) (storeInto (destroy prog n)) p e >>=
          fun _ => pure env) := by
  rw [execStmt, plain.assign p]
  simp [plain.takes]

/-- A declaration from a confined initializer allocates the new local after
any cells its initializer already allocated. It can start blank. -/
theorem execLocalDecl {prog : Program} {env vars m x t init fuel} (named : x ≠ "_")
    (frame : ScalarFrame prog m.store vars env) (fresh : ∀ u ∈ vars, u.name ≠ x) (ty : LocalTy t)
    (plain : ∀ e, init = some e → PlainValue e)
    (value : ∀ e, init = some e → ∀ n ≤ fuel, Executes (evalExpr prog n env e true) m
      (fun v store => LocalValue t v ∧ ScalarFrame prog store vars env ∧ Confined env env m.store store)) (refs : Bool) :
    Executes (execStmt prog fuel refs env (.decl x t init)) m (fun env' store =>
      (∃ loc, env' = (x, scalarBinding loc t) :: env) ∧
      ScalarFrame prog store (scalarLocal x t init.isSome :: vars) env' ∧
      Confined env env' m.store store) := by
  cases fuel with
  | zero => exact Executes.out m _
  | succ n =>
    rw [execStmt_decl named plain]
    unfold declareWith
    have grow (s : Machine) (after : ScalarFrame prog s.store vars env)
        (confined : Confined env env m.store s.store) (v) (cell : ScalarCell (scalarLocal x t init.isSome) v) :
        Executes (do pure ((x, ⟨← alloc v, true, t, false, none⟩) :: env)) s (fun env' store =>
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
      simp only [bind_assoc]
      apply (value e rfl n (Nat.le_succ n)).bind
      rintro w s ⟨typed, after, confined⟩
      rw [(plain e rfl).moved, pure_bind]
      exact grow s after confined w.narrow (ScalarCell.initial typed.narrow)

/-- A declaration of a local may start initialized or blank. An
initializer runs first, gives a value of the local's type, and may
overwrite the store by calling a function; the new cell follows every cell
it leaves. -/
theorem execDecl {prog : Program} {env vars m x t init fuel} (named : x ≠ "_")
    (frame : ScalarFrame prog m.store vars env) (fresh : ∀ u ∈ vars, u.name ≠ x) (ty : LocalTy t)
    (plain : ∀ e, init = some e → PlainValue e)
    (value : ∀ e, init = some e → ∀ n ≤ fuel, Executes (evalExpr prog n env e true) m
      (fun v store => LocalValue t v ∧ Overwrites env m.store store)) (refs : Bool) :
    Executes (execStmt prog fuel refs env (.decl x t init)) m (fun env' store =>
      (∃ loc, env' = (x, scalarBinding loc t) :: env) ∧
      ScalarFrame prog store (scalarLocal x t init.isSome :: vars) env' ∧
      Confined env env' m.store store) := by
  apply execLocalDecl named frame fresh ty plain _ refs
  intro e equal n enough
  exact (value e equal n enough).weaken fun _ _ ⟨typed, grown⟩ =>
    ⟨typed, frame.overwrite grown, Confined.ofOverwrites grown⟩

/-- The target of a variable assignment is located after evaluating its
right side, which may call a function; locating it changes nothing, and the
value is then stored there. -/
theorem assignVariable {prog : Program} {env m x loc e} {v : VarState} {q : Value → Array Value → Prop}
    {post : Unit → Array Value → Prop} {ret} {store : Value → Ref → EvalM Unit}
    {conv : Option Conv} (name : env.lookup x = some (varBinding loc v conv)) (fuel : Nat)
    (value : Executes (evalExpr prog fuel env e true) m q ret)
    (next : ∀ w (s : Machine), q w s.store → Executes (store w ⟨loc, []⟩) s post ret) :
    Executes (assignTo prog env (placeRef prog fuel env) (evalOperand prog fuel env)
      (loadOperand prog fuel env) (evalExpr prog fuel env) (evalExpr prog fuel env · true)
      (loadGetter prog fuel env) store (.var x) e) m post ret := by
  simp only [assignTo, splitPlace, name, varBinding, Option.any_some, Bool.false_eq_true, ite_false, Interp.intElem,
    fixIndices, locatedDrops_self, pure_bind]
  apply value.bind
  intro w s hw
  exact (readVariableRef name prog fuel s).bindExec (next w s hw)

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
    (writable : old.access = .owned ∨ old.access = .mutable) (plain : PlainValue e)
    (notStruct : ∀ S, old.ty ≠ .struct S) (newCell : ∀ w, LocalValue old.ty w → ScalarCell new w) (refs : Bool)
    (value : ∀ n < fuel, Executes (evalExpr prog n env e true) m (fun w store =>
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
    rw [execStmt_assign plain]
    apply Executes.nested 1
    refine Executes.bind (q := fun _ store => ScalarFrame prog store (setVar.go new vars) env ∧ Confined env env m.store store)
      (assignVariable binding n (value n (Nat.lt_succ_self n)) ?_) fun _ _ held => Executes.pure ⟨rfl, held⟩
    rintro w s ⟨hw, afterEval, confined⟩
    obtain ⟨loc', prior, binding', slot, cell⟩ := afterEval.lookupLocal member scalarAccess notStruct
    rw [binding] at binding'
    cases binding'
    unfold storeInto
    apply (inspectRoot slot).bindExec
    apply (writeRoot slot w.narrow).bind
    intro _ state stored
    have named : ∃ b ∈ env, b.2.ref.loc = loc := ⟨_, lookup_mem binding, rfl⟩
    have ready : ScalarFrame prog state.store (setVar.go new vars) env ∧ Confined env env m.store state.store :=
      ⟨stored ▸ afterEval.writeVar member name type access
        (by rcases writable with h | h <;> rw [h] <;> nofun) lookup (newCell w.narrow hw.narrow),
        confined.trans (stored ▸ Confined.set w.narrow named fun s fs eq => by
          rw [slot] at eq
          exact cell.notStruct s fs (Option.some.inj eq))⟩
    by_cases empty : prior.empty = true
    · simpa only [empty, ite_true] using Executes.pure ready
    · simp only [empty]
      exact (destroyLocal (cell.nonempty empty) prog n state).executes.weaken fun _ _ ⟨_, same⟩ => same ▸ ready

end MojoGrimoire.Soundness
