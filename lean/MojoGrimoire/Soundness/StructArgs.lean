import MojoGrimoire.Soundness.StructGrammar
import MojoGrimoire.Soundness.StructConstruct
import MojoGrimoire.Soundness.ScalarBind

/-!
A read-only struct parameter can borrow an existing place or a
temporary. Forwarding a read-only borrow extends its field path.
Construction allocates a fresh cell after evaluating the expression,
which may write permitted fields. The argument traversal accounts
for each temporary separately.

A borrowed list argument uses an existing whole cell.
-/

namespace MojoGrimoire.Soundness

variable {building : Bool}
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- The cells of the temporaries among the evaluated arguments `ps`. -/
def pendingTemps : List Pending → List Nat
  | .arg (.temp r) :: ps => r.loc :: pendingTemps ps
  | .arg (.tempBack _ r) :: ps => r.loc :: pendingTemps ps
  | _ :: ps => pendingTemps ps
  | [] => []

/-- Reading evaluated arguments passes the temporaries they hold. -/
theorem tempLocs_map (store : Array Value) :
    ∀ ps : List Pending, tempLocs (ps.map (pendingValue store)) = pendingTemps ps
  | [] => rfl
  | p :: ps => by
    rcases p with (_ | _ | _ | _) | _ | _ | _ | _ | _ <;>
      simp [tempLocs, pendingTemps, pendingValue, tempLocs_map store ps]

/-- The temporaries of a list of evaluated arguments are those of its
first, then those of the rest. -/
theorem pendingTemps_cons (p : Pending) (ps : List Pending) :
    pendingTemps (p :: ps) = pendingTemps [p] ++ pendingTemps ps := by
  rcases p with (_ | _ | _ | _) | _ | _ | _ | _ | _ <;> rfl

/-- A struct parameter is passed by reference. -/
theorem passedByValue_struct {prog : Program} {prm : Param} (h : structParam prog prm = true) :
    passedByValue prog prm = false ∧ prm.conv = .read := by
  simp only [structParam, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨conv, ty⟩ := h
  refine ⟨?_, conv⟩
  split at ty
  · rename_i s hs
    simp only [Option.any_eq_true] at ty
    obtain ⟨sd, found, reg⟩ := ty
    rw [Check.passedByValue_read prog conv, hs, Check.byValueIn_struct, found]
    simpa using reg
  · cases ty

/-- A parameter that an argument of the fragment is passed to: `read`,
`var` or `mut`, and passed by reference only when it is `mut` or a struct
parameter. Each parameter of a scalar function, each struct parameter, and
each field of a construction is one. -/
def ArgParam (prog : Program) (prm : Param) : Prop :=
  (prm.conv = .read ∨ prm.conv = .owned ∨ prm.conv = .mutable) ∧
    (passedByValue prog prm = false → prm.conv = .mutable ∨ structParam prog prm = true)

theorem ArgParam.scalar {prog : Program} {prm : Param} (h : scalarParam prm = true) : ArgParam prog prm := by
  refine ⟨(scalarParam_parts h).1, fun byRef => .inl ?_⟩
  rw [passedByValue_scalar h] at byRef
  simpa using byRef

theorem ArgParam.struct {prog : Program} {prm : Param} (h : structParam prog prm = true) : ArgParam prog prm :=
  ⟨.inl (passedByValue_struct h).2, fun _ => .inr h⟩

theorem ArgParam.owned {prog : Program} {prm : Param} (h : prm.conv = .owned) : ArgParam prog prm :=
  ⟨.inr (.inl h), fun byRef => by simp [Check.passedByValue_owned prog h] at byRef⟩

/-- Preparing a list variable for either borrowing convention passes the
existing root, without a temporary. Permission to borrow it is separate. -/
theorem prepareArg_listRoot {env : Env} {x : Name} {loc : Nat} {v : VarState} {c : Conv}
    (lookup : env.lookup x = some (varBinding loc v)) (borrow : c = .read ∨ c = .mutable)
    (prog : Program) (fuel : Nat) (m : Machine) (name : Name) (u : Ty)
    (operand : Expr → EvalM Operand) (result copyResult : Expr → EvalM Result) :
    ReadOnly (prepareArg prog (placeRef prog fuel env) operand result copyResult
      ⟨c, name, .list u⟩ (.place (.var x))) m (.arg (.place ⟨loc, []⟩)) := by
  rcases borrow with rfl | rfl <;>
    exact (readVariableRef lookup prog fuel m).bind (ReadOnly.pure _ _)

/-- Preparing a list variable for a read-only parameter borrows its root,
including when forwarding a read-only parameter. -/
theorem prepareArg_readList {prog : Program} {vars : List VarState} {env : Env} {m : Machine}
    {x : Name} {v : VarState} {u : Ty} (frame : ScalarFrame prog m.store vars env building)
    (found : vars.find? (·.name == x) = some v) (access : ScalarAccess v.access)
    (ty : v.ty = .list u) (elem : u = .int ∨ u = .bool) (init : initialized v.uninit [] = true)
    (fuel : Nat) (name : Name) (operand : Expr → EvalM Operand) (result copyResult : Expr → EvalM Result) :
    ∃ loc, ArgAt prog env m.store ⟨.read, name, .list u⟩ (.place ⟨loc, []⟩) ∧
      ReadOnly (prepareArg prog (placeRef prog fuel env) operand result copyResult
        ⟨.read, name, .list u⟩ (.place (.var x))) m (.arg (.place ⟨loc, []⟩)) := by
  obtain ⟨loc, es, lookup, slot, typed⟩ := frame.lookupList found access ty init
  refine ⟨loc, .inr (.inr ⟨rfl, rfl, ⟨_, lookup_mem lookup, rfl, ty⟩, u, rfl, es, slot, .list elem typed⟩), ?_⟩
  exact prepareArg_listRoot lookup (.inl rfl) prog fuel m name u operand result copyResult

/-- Passing a struct parameter or one of its struct fields on appends
the field path to the borrow without allocating or changing any cell. -/
theorem prepareArg_forward {prog : Program} {vars : List VarState} {env : Env} {prm : Param} {a : Expr}
    (borrowed : Forwarded prog vars a prm) (n : Nat) (m : Machine)
    (frame : ScalarFrame prog m.store vars env building) :
    Executes (prepareArg prog (placeRef prog n env) (evalOperand prog n env) (evalResult prog n env ·)
      (fun a => match (generalizing := false) n with
        | 0 => fail .outOfFuel
        | k + 1 => evalResult prog k env a) prm a) m
      (fun p store => PendingAt prog env store prm p ∧ Overwrites env m.store store ∧
        placeLocs [prm] [p] = (mutNames [a] [prm]).map (cellOf env) ∧
        (∀ l ∈ pendingTemps [p], m.store.size ≤ l ∧ l < store.size) ∧
        (∀ b r, p ≠ .arg (.tempBack b r))) := by
  obtain ⟨param, p, x, v, rfl, root, found, read, ⟨S, hS⟩, typed⟩ := borrowed
  obtain ⟨byRef, conv⟩ := passedByValue_struct param
  have name : v.name = x := eq_of_beq (List.find?_some (p := fun v : VarState => v.name == x) found)
  obtain ⟨r, w, lookup, held, cell⟩ := frame.lookupAny (List.mem_of_find?_eq_some found) (.inr (.inl read))
  rw [name] at lookup
  obtain ⟨-, scalar⟩ | ⟨cell, structRoot⟩ := cell
  · have ty := scalar.ty
    rw [hS] at ty
    rcases ty with (h | h) | ⟨_, h, -⟩ <;> cases h
  obtain ⟨steps, path⟩ := fieldSteps_of_root root
  obtain ⟨w', part, whole⟩ := cell.whole.get (fieldPath_of_typeOf p steps _ path (typeOfPath_of_pathTy typed))
  obtain ⟨c, slot, inner⟩ := Option.bind_eq_some_iff.mp held
  simp only [prepareArg, conv, byRef, Bool.false_eq_true, ite_false]
  refine ((placeRef_fields (prog := prog) lookup m p steps n path).bind
    (ReadOnly.pure (Pending.arg (.place _)) m)).executes.weaken fun _ _ ⟨eq, same⟩ => ?_
  subst eq same
  refine ⟨.inr (.inl ⟨.inl ⟨conv, structParam_ty param⟩, ⟨_, lookup_mem lookup, rfl, ⟨steps, rfl⟩⟩, structRoot,
    w', ?_, whole⟩), Overwrites.refl _ _, by simp [placeLocs, conv, mutNames],
    by simp [pendingTemps], by rintro b r ⟨⟩⟩
  simp [partAt, partBinding, slot, Value.get_append, inner, part]

/-- An argument of a struct parameter, a construction of a whole value of
its type, is evaluated into a temporary at the end of the store it leaves. -/
theorem prepareArg_struct {prog : Program} {policy} {ctx : EvalContext prog} {vars : List VarState} {env : Env} {prm : Param} {a : Expr}
    (param : structParam prog prm = true) (typed : ScalarTypedIn policy prog True vars a prm.ty)
    (runs : StructRunsAt prog ctx vars env a prm.ty) (n : Nat) (m : Machine) (calls : ctx.ready n)
    (frame : ScalarFrameAt ctx.parts prog m.store vars env building) :
    Executes (prepareArg prog (placeRef prog n env) (evalOperand prog n env) (evalResult prog n env ·)
      (fun a => match (generalizing := false) n with
        | 0 => fail .outOfFuel
        | k + 1 => evalResult prog k env a) prm a) m
      (fun p store => PendingAt prog env store prm p ctx.parts ∧ OverwritesAt ctx.fields env m.store store ∧
        (∀ r, p ≠ .arg (.place r)) ∧
        (∀ l ∈ pendingTemps [p], m.store.size ≤ l ∧ l < store.size) ∧
        (∀ b r, p ≠ .arg (.tempBack b r))) := by
  obtain ⟨byRef, conv⟩ := passedByValue_struct param
  have isStruct := structParam_ty param
  by_cases notCons : NotConstruct prog a
  · obtain ⟨S, hS⟩ := isStruct
    rcases typed.valueTy notCons with h | h | h <;> rw [hS] at h <;> cases h
  generalize hty : prm.ty = t at typed runs
  cases typed with
  | @construct S _ args _ cons | @initializer S _ _ args _ cons =>
    have late : Interp.lateCall prog (.call S args) = none := by
      simp [Interp.lateCall, Check.lateGetter_of_none prog (calleeMethod_constructs cons)]
    refine (prepareConstruct conv byRef late ((runs n m calls frame).1)).weaken
      fun p store ⟨s0, v, grown, whole, hp, hs⟩ => ?_
    subst hp hs
    have size : m.store.size ≤ s0.size := grown.size
    refine ⟨⟨conv, rfl, ⟨S, hty⟩, v, by simp, hty ▸ whole⟩, grown.trans ((Overwrites.push _ _ _).within (by simp)),
      by rintro r ⟨⟩, fun l mem => ?_, by rintro b r ⟨⟩⟩
    simp only [pendingTemps, List.mem_singleton] at mem
    subst mem
    exact ⟨size, by simp⟩
  | @call f fd args callee =>
    refine absurd (fun S as eq => ?_) notCons
    cases eq
    simp [constructs, findStruct_free callee.free]
  | len free | lenList free =>
    refine absurd (fun S as eq => ?_) notCons
    cases eq
    simp [constructs, findStruct_free free]
  | print =>
    obtain ⟨S, hS⟩ := isStruct
    rw [hty] at hS
    cases hS
  | int | bool | var | refVar | elem | unary | binary | field =>
    exact absurd (fun S as eq => by cases eq) notCons

/-- An evaluated argument of a scalar parameter is no temporary, unless it
is the temporary that an element of an `Int` passed `mut` is copied into. -/
theorem pendingTemps_scalar {parts} {prog : Program} {env : Env} {store : Array Value} {prm : Param} {p : Pending}
    (param : scalarParam prm = true) (h : PendingAt prog env store prm p parts)
    (noBack : ∀ b r, p ≠ .arg (.tempBack b r)) : pendingTemps [p] = [] := by
  match p, h with
  | .arg (.temp _), ⟨_, _, ⟨S, ty⟩, _⟩ =>
    rcases (scalarParam_parts param).2 with t | t <;> rw [ty] at t <;> cases t
  | .arg (.tempBack _ _), _ => exact absurd rfl (noBack _ _)
  | .arg (.value _), _ | .arg (.place _), _ | .copy _, _ | .load _, _ => rfl

end MojoGrimoire.Soundness
