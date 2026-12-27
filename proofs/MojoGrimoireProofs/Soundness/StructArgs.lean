import MojoGrimoireProofs.Soundness.StructGrammar
import MojoGrimoireProofs.Soundness.StructConstruct
import MojoGrimoireProofs.Soundness.ScalarBind
import MojoGrimoireProofs.Soundness.Uncopied

/-!
The arguments of a call of a function whose parameters are scalars or
`read` parameters of a struct type. Each argument is evaluated in order,
without being read. A scalar argument is evaluated as for a function with
scalar parameters. A struct argument forwards a read-only borrow at
its field path or constructs a value in a fresh temporary. The temporaries of a
call lie past every cell that the caller had, in distinct cells, and a
later argument, which may overwrite only scalars in the caller's cells,
leaves them as they are.

Separately, preparing a borrowed list argument borrows a whole cell.
-/

namespace MojoGrimoire.Soundness

variable {building : Bool}
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- The cells of the temporaries among the evaluated arguments `ps`. -/
def pendingTemps : List Pending → List Nat
  | .arg (.temp r) :: ps => r.loc :: pendingTemps ps
  | _ :: ps => pendingTemps ps
  | [] => []

/-- Reading evaluated arguments passes the temporaries they hold. -/
theorem tempLocs_map (store : Array Value) :
    ∀ ps : List Pending, tempLocs (ps.map (pendingValue store)) = pendingTemps ps
  | [] => rfl
  | p :: ps => by
    rcases p with (_ | _ | _ | _) | _ | _ | _ | _ | _ | _ <;>
      simp [tempLocs, pendingTemps, pendingValue, tempLocs_map store ps]

/-- The temporaries of a list of evaluated arguments are those of its
first, then those of the rest. -/
theorem pendingTemps_cons (p : Pending) (ps : List Pending) :
    pendingTemps (p :: ps) = pendingTemps [p] ++ pendingTemps ps := by
  rcases p with (_ | _ | _ | _) | _ | _ | _ | _ | _ | _ <;> rfl

/-- A struct parameter is passed by reference. -/
theorem passedByValue_struct {prog : Program} {prm : Param} (h : structParam prog prm = true) :
    passedByValue prog prm = false ∧ prm.conv = .read := by
  simp only [structParam, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨conv, ty⟩ := h
  refine ⟨?_, conv⟩
  split at ty
  · rename_i s hs
    simp only [Bool.and_eq_true, Option.any_eq_true] at ty
    obtain ⟨-, sd, found, reg⟩ := ty
    rw [Check.passedByValue_read prog conv, hs, Check.byValueIn_struct, Check.dataStruct_found found]
    simpa using reg
  · cases ty

/-- A parameter that an argument of the fragment is passed to: `read`,
`var` or `mut`, passed by reference only when it is `mut` or a struct
parameter, and no view. Each parameter of a scalar function, each struct parameter, and
each field of a construction is one. -/
def ArgParam (prog : Program) (prm : Param) : Prop :=
  (prm.conv = .read ∨ prm.conv = .owned ∨ prm.conv = .mutable) ∧
    (passedByValue prog prm = false → prm.conv = .mutable ∨ structParam prog prm = true) ∧
    isView prm.ty = false ∧ holdsPointer prm.ty = false

theorem ArgParam.scalar {prog : Program} {prm : Param} (h : scalarParam prm = true) : ArgParam prog prm := by
  refine ⟨(scalarParam_parts h).1, fun byRef => .inl ?_, by rcases (scalarParam_parts h).2 with ty | ty <;> rw [ty] <;> exact ⟨rfl, rfl⟩⟩
  rw [passedByValue_scalar h] at byRef
  simpa using byRef

theorem ArgParam.struct {prog : Program} {prm : Param} (h : structParam prog prm = true) : ArgParam prog prm :=
  ⟨.inl (passedByValue_struct h).2, fun _ => .inr h, by
    obtain ⟨S, ty, own⟩ := structParam_own h; rw [ty]; exact ⟨rfl, holdsPointer_struct own⟩⟩

/-- A scalar or a struct parameter holds no pointer. -/
theorem plainParam {prog : Program} {prm : Param} (h : scalarParam prm = true ∨ structParam prog prm = true) :
    holdsPointer prm.ty = false :=
  (h.elim ArgParam.scalar (ArgParam.struct (prog := prog))).2.2.2

theorem ArgParam.owned {prog : Program} {prm : Param} (h : prm.conv = .owned)
    (noView : isView prm.ty = false ∧ holdsPointer prm.ty = false) :
    ArgParam prog prm :=
  ⟨.inr (.inl h), fun byRef => by simp [Check.passedByValue_owned prog h] at byRef, noView⟩

/-- Preparing a list variable for either borrowing convention passes the
existing root, without a temporary. Permission to borrow it is separate. -/
theorem prepareArg_listRoot {env : Env} {x : Name} {loc : Nat} {v : VarState} {c : Conv} {conv : Option Conv}
    (lookup : env.lookup x = some (varBinding loc v conv)) (borrow : c = .read ∨ c = .mutable)
    (prog : Program) (fuel : Nat) (m : Machine) (name : Name) (u : Ty)
    (operand : Expr → EvalM Operand) (result copyResult : Expr → EvalM Result) :
    ReadOnly (prepareArg prog env (placeRef prog fuel env) operand result copyResult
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
      ReadOnly (prepareArg prog env (placeRef prog fuel env) operand result copyResult
        ⟨.read, name, .list u⟩ (.place (.var x))) m (.arg (.place ⟨loc, []⟩)) := by
  obtain ⟨loc, es, cap, ⟨_, lookup⟩, slot, typed⟩ := frame.lookupList found access ty init
  refine ⟨loc, .inr (.inr ⟨rfl, rfl, ⟨_, frame.seenNamed found lookup, rfl, ty⟩, u, rfl, es, cap, slot, .list elem typed.1 typed.2⟩), ?_⟩
  exact prepareArg_listRoot lookup (.inl rfl) prog fuel m name u operand result copyResult

/-- Passing a struct parameter or one of its struct fields on appends
the field path to the borrow without allocating or changing any cell. -/
theorem prepareArg_forward {prog : Program} {vars : List VarState} {env : Env} {prm : Param} {a : Expr}
    (borrowed : Forwarded prog vars a prm) (n : Nat) (m : Machine)
    (frame : ScalarFrame prog m.store vars env building) :
    Executes (prepareArg prog env (placeRef prog n env) (evalOperand prog n env) (evalResult prog n env ·)
      (fun a => match (generalizing := false) n with
        | 0 => fail .outOfFuel
        | k + 1 => evalResult prog k env a) prm a) m
      (fun p store => PendingAt prog env store prm p ∧ Overwrites env m.store store ∧
        placeLocs [prm] [p] = (mutNames [a] [prm]).map (cellOf env) ∧
        (∀ l ∈ pendingTemps [p], m.store.size ≤ l ∧ l < store.size)) := by
  obtain ⟨param, p, x, v, rfl, root, found, read, ⟨S, hS⟩, typed⟩ := borrowed
  obtain ⟨byRef, conv⟩ := passedByValue_struct param
  have name : v.name = x := eq_of_beq (List.find?_some (p := fun v : VarState => v.name == x) found)
  obtain ⟨r, w, ⟨_, lookup⟩, held, cell⟩ := frame.lookupAny (List.mem_of_find?_eq_some found) (.inr (.inl read))
  rw [name] at lookup
  obtain ⟨-, scalar⟩ | ⟨cell, structRoot⟩ := cell
  · have ty := scalar.ty
    rw [hS] at ty
    rcases ty with (h | h) | ⟨_, h, -⟩ <;> cases h
  obtain ⟨steps, path⟩ := fieldSteps_of_root root typed
  have declared := fieldPath_of_typeOf p steps _ path typed
  obtain ⟨w', part, whole⟩ := cell.whole.part declared
  obtain ⟨c, slot, inner⟩ := Option.bind_eq_some_iff.mp held
  simp only [prepareArg, conv, byRef, Bool.false_eq_true, ite_false]
  refine ((placeRef_fields (prog := prog) lookup m p steps n declared path).bind
    (ReadOnly.pure (Pending.arg (.place _)) m)).executes.weaken fun _ _ ⟨eq, same⟩ => ?_
  subst eq same
  refine ⟨.inr (.inl ⟨.inl ⟨conv, structParam_ty param⟩, ⟨_, frame.seenNamed found lookup, rfl, ⟨steps, rfl⟩⟩, structRoot,
    w', ?_, whole⟩), Overwrites.refl _ _, by simp [placeLocs, conv, mutNames],
    by simp [pendingTemps]⟩
  simp [partAt, partBinding, slot, Value.part_append, inner, part]

/-- An argument of a struct parameter, a construction of a whole value of
its type, is evaluated into a temporary at the end of the store it leaves. -/
theorem prepareArg_struct {prog : Program} {vars : List VarState} {env : Env} {prm : Param} {a : Expr}
    (param : structParam prog prm = true) (typed : ScalarTyped prog vars a prm.ty)
    (runs : StructRuns prog vars env a prm.ty) (n : Nat) (m : Machine) (calls : SafeCalls prog n)
    (frame : ScalarFrame prog m.store vars env building) :
    Executes (prepareArg prog env (placeRef prog n env) (evalOperand prog n env) (evalResult prog n env ·)
      (fun a => match (generalizing := false) n with
        | 0 => fail .outOfFuel
        | k + 1 => evalResult prog k env a) prm a) m
      (fun p store => PendingAt prog env store prm p ∧ Overwrites env m.store store ∧
        placeLocs [prm] [p] = (mutNames [a] [prm]).map (cellOf env) ∧
        (∀ l ∈ pendingTemps [p], m.store.size ≤ l ∧ l < store.size)) := by
  obtain ⟨byRef, conv⟩ := passedByValue_struct param
  have notMut : mutNames [a] [prm] = [] := by simp [mutNames, conv]
  rw [notMut]
  have isStruct := structParam_ty param
  by_cases notCons : NotConstruct prog a
  · obtain ⟨S, hS⟩ := isStruct
    rcases typed.valueTy notCons with h | h | h <;> rw [hS] at h <;> cases h
  have late := lateOperand_typed typed env
  generalize hty : prm.ty = t at typed runs
  cases typed with
  | @construct S _ args _ cons | @initializer S _ _ args _ cons =>
    refine (prepareConstruct conv byRef late.2.2.2 late.2.2.1 ((runs n m calls frame).1)).weaken
      fun p store ⟨s0, v, grown, whole, hp, hs⟩ => ?_
    subst hp hs
    have size : m.store.size ≤ s0.size := grown.size
    refine ⟨⟨conv, rfl, ⟨S, hty⟩, v, by simp, hty ▸ whole⟩, grown.trans (Overwrites.push _ _ _),
      rfl, fun l mem => ?_⟩
    simp only [pendingTemps, List.mem_singleton] at mem
    subst mem
    exact ⟨size, by simp⟩
  | @call f fd args callee =>
    refine absurd (fun S as eq => ?_) notCons
    cases eq
    simp [constructs_free callee.free]
  | len free | lenList free =>
    refine absurd (fun S as eq => ?_) notCons
    cases eq
    simp [constructs_free free]
  | print =>
    obtain ⟨S, hS⟩ := isStruct
    rw [hty] at hS
    cases hS
  | int | bool | var | refVar | elem | unary | binary | short | field =>
    exact absurd (fun S as eq => by cases eq) notCons

/-- An evaluated argument of a scalar parameter is no temporary. -/
theorem pendingTemps_scalar {prog : Program} {env : Env} {store : Array Value} {prm : Param} {p : Pending}
    (param : scalarParam prm = true) (h : PendingAt prog env store prm p) : pendingTemps [p] = [] := by
  match p, h with
  | .arg (.temp _), ⟨_, _, ⟨S, ty⟩, _⟩ =>
    rcases (scalarParam_parts param).2 with t | t <;> rw [ty] at t <;> cases t
  | .arg (.value _), _ | .arg (.place _), _ | .copy _, _ | .load _, _ => rfl

/-- No evaluated argument of the fragment is written back after its call. -/
theorem PendingAt.noBack {prog : Program} {env : Env} {store : Array Value} {prm : Param} {p : Pending}
    (h : PendingAt prog env store prm p) (r : Ref) (back : EvalM Unit) (made : List Ref) :
    p ≠ .arg (.tempWith r back made) := by
  rintro rfl
  exact h

/-- An ordinary callee is no setter, whose value is evaluated first. -/
theorem setterCallee_ordinary {f : Name} (ordinary : Check.OrdinaryCallee f) : setterCallee f = false := ordinary.notSetter

/-- Evaluating the arguments of a call to a function whose parameters are
scalars or `read` struct parameters, without reading them, gives for each
parameter an argument of it, after the ones evaluated before, passes by
reference the cells of the variables passed `mut`, in order, puts each
construction into a temporary past every cell of the store it starts
from, each in a cell of its own, and overwrites only scalars in cells of
the variables. -/
theorem evalArgs_typed {prog : Program} {vars : List VarState} {env : Env} {callee : Name}
    (setter : setterCallee callee = false) (maker : isCopyMaker callee = false) :
    ∀ (params : List Param) (args : List Expr) (acc : List (Pending × Expr)) (fuel : Nat) (m : Machine),
      (∀ prm ∈ params, scalarParam prm = true ∨ structParam prog prm = true) →
      args.length = params.length →
      (∀ a prm, (a, prm) ∈ args.zip params → ¬ Forwarded prog vars a prm → ScalarTyped prog vars a prm.ty) →
      (∀ a prm, (a, prm) ∈ args.zip params → prm.conv = .mutable → ∃ x, a = .place (.var x)) →
      (∀ a prm, (a, prm) ∈ args.zip params → ¬ Forwarded prog vars a prm → TypedRuns prog vars env a prm.ty) →
      SafeCalls prog fuel → ScalarFrame prog m.store vars env building →
      Executes (evalArgs prog fuel env params args acc callee) m (fun ps store => ∃ new,
        ps = acc.reverse.map (·.1) ++ new ∧ new.length = params.length ∧
        (∀ prm p, (prm, p) ∈ params.zip new → PendingAt prog env store prm p) ∧
        placeLocs params new = (mutNames args params).map (cellOf env) ∧ Overwrites env m.store store ∧
        (pendingTemps new).Nodup ∧ (∀ l ∈ pendingTemps new, m.store.size ≤ l ∧ l < store.size))
  | _, _, _, 0, _, _, _, _, _, _, _, _ => Executes.out _ _
  | [], [], acc, n + 1, m, _, _, _, _, _, _, _ =>
    RunsAs.executes (argsDone ⟨[], by simp, rfl, by simp, rfl, Overwrites.refl _ _, .nil, by simp [pendingTemps]⟩)
  | [], _ :: _, _, _ + 1, _, _, length, _, _, _, _, _
  | _ :: _, [], _, _ + 1, _, _, length, _, _, _, _, _ => by
    simp at length
  | prm :: tail, a :: rest, acc, n + 1, m, each, length, typed, places, runs, calls,
      frame => by
    have split : mutNames (a :: rest) (prm :: tail) = mutNames [a] [prm] ++ mutNames rest tail := by
      simp [mutNames]
    have here : Executes (prepareArg prog env (placeRef prog n env) (evalOperand prog n env)
        (evalResult prog n env ·) (fun a => match (generalizing := false) n with
          | 0 => fail .outOfFuel
          | k + 1 => evalResult prog k env a) prm a) m
        (fun p store => PendingAt prog env store prm p ∧ Overwrites env m.store store ∧
          placeLocs [prm] [p] = (mutNames [a] [prm]).map (cellOf env) ∧
          (∀ l ∈ pendingTemps [p], m.store.size ≤ l ∧ l < store.size)) := by
      by_cases borrowed : Forwarded prog vars a prm
      · exact prepareArg_forward borrowed n m frame
      rcases each prm (.head _) with param | param
      · have scalar := (scalarParam_parts param).2
        have value : ValueTy prm.ty := by rcases scalar with h | h <;> simp [ValueTy, h]
        have arg := typed a prm (by simp) borrowed
        exact (prepareArg_scalar param arg.shape arg
          (places a prm (by simp))
          ((runs a prm (by simp) borrowed).1 value) n m (calls.mono (Nat.le_succ n))
          frame).weaken fun p store ⟨pending, grown, locs⟩ =>
            ⟨pending, grown, locs, by simp [pendingTemps_scalar param pending]⟩
      · obtain ⟨S, hS⟩ := structParam_ty param
        exact prepareArg_struct param (typed a prm (by simp) borrowed) ((runs a prm (by simp) borrowed).2 S hS) n m
          (calls.mono (Nat.le_succ n)) frame
    have noIndex : ∀ q, a = .place q → intElemAt prog env q = false := by
      intro q hq
      by_cases borrowed : Forwarded prog vars a prm
      · obtain ⟨-, p, x, _, rfl, root, -⟩ := borrowed
        cases hq
        cases q <;> first | rfl | simp [placeRoot] at root
      have typedA : ScalarTyped prog vars (.place q) prm.ty := hq ▸ typed a prm (by simp) borrowed
      generalize hty : prm.ty = t at typedA
      cases q with
      | var x => rfl
      | field p f => rfl
      | transferred p => rfl
      | deref p => rfl
      | index p i =>
        cases typedA with
        | field _ _ _ _ typed _ => simp [pathTy] at typed
        | elem found access list _ init _ =>
          obtain ⟨loc, _, _, ⟨_, lookup⟩, -, -⟩ := frame.lookupList found access list (init trivial)
          simp [intElemAt, Interp.placeTy, lookup, varBinding, list, Ty.isNum]
    have still : a.moved? = none := by
      by_cases borrowed : Forwarded prog vars a prm
      · obtain ⟨-, p, x, _, rfl, -⟩ := borrowed; rfl
      · have typedA := typed a prm (by simp) borrowed
        generalize prm.ty = t at typedA
        cases typedA <;> rfl
    have made : a.copied? = none := by
      by_cases borrowed : Forwarded prog vars a prm
      · obtain ⟨-, p, x, _, rfl, -⟩ := borrowed; rfl
      · exact (typed a prm (by simp) borrowed).uncopied.1
    have notRef : prm.conv ≠ .ref := by
      rcases each prm (.head _) with param | param
      · rcases (scalarParam_parts param).1 with h | h | h <;> simp [h]
      · simp [(passedByValue_struct param).2]
    refine RunsAs.executes (argsOrder setter maker notRef still made (P := fun p s =>
        PendingAt prog env s.store prm p ∧ Overwrites env m.store s.store ∧
        placeLocs [prm] [p] = (mutNames [a] [prm]).map (cellOf env) ∧
        (∀ l ∈ pendingTemps [p], m.store.size ≤ l ∧ l < s.store.size))
      (here.runs.bind fun p s hp => ?_)
      fun p s ⟨pending, grown, locs, temps⟩ => ?_)
    · rw [intElemArg_eq_pure prog env prm a p noIndex]; exact RunsAs.pure hp
    refine (evalArgs_typed setter maker tail rest ((p, a) :: acc) n s (fun q mem => each q (.tail _ mem))
      (by simpa using length)
      (fun b q mem => typed b q (by simp [mem])) (fun b q mem => places b q (by simp [mem]))
      (fun b q mem => runs b q (by simp [mem])) (calls.mono (Nat.le_succ n))
      (frame.overwrite grown)).runs.weaken ?_
    rintro ps store ⟨new, rfl, len, pendingRest, locsRest, later, nodup, high⟩
    refine ⟨p :: new, by simp, by simp [len], fun q b mem => ?_, ?_, grown.trans later, ?_, ?_⟩
    · simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at mem
      rcases mem with ⟨rfl, rfl⟩ | mem
      · exact pending.overwrite later
      · exact pendingRest q b mem
    · rw [placeLocs_cons, locs, locsRest, split, List.map_append]
    · rw [pendingTemps_cons]
      refine List.nodup_append.mpr ⟨?_, nodup, fun l hl l' hl' eq => ?_⟩
      · rcases p with (_ | _ | _ | _) | _ | _ | _ | _ | _ | _ <;> simp [pendingTemps]
      · have := (temps l hl).2
        have := (high l' hl').1
        omega
    · intro l mem
      rw [pendingTemps_cons, List.mem_append] at mem
      rcases mem with mem | mem
      · exact ⟨(temps l mem).1, Nat.lt_of_lt_of_le (temps l mem).2 later.size⟩
      · exact ⟨Nat.le_trans grown.size (high l mem).1, (high l mem).2⟩

end MojoGrimoire.Soundness
