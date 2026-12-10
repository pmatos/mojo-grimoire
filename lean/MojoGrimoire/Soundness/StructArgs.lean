import MojoGrimoire.Soundness.StructConstruct
import MojoGrimoire.Soundness.ScalarBind

/-!
The arguments of a call of a function whose parameters are scalars or
`read` parameters of a struct type. Each argument is evaluated in order,
without being read. A scalar argument is evaluated as for a function with
scalar parameters. The argument of a struct parameter is a construction:
it is evaluated into a temporary, a new cell at the end of the store,
which holds a whole value of the parameter's type. The temporaries of a
call lie past every cell that the caller had, in distinct cells, and a
later argument, which may overwrite only scalars in the caller's cells,
leaves them as they are.
-/

namespace MojoGrimoire.Soundness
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

/-- An argument of a struct parameter, a construction of a whole value of
its type, is evaluated into a temporary at the end of the store it leaves. -/
theorem prepareArg_struct {prog : Program} {vars : List VarState} {env : Env} {prm : Param} {a : Expr}
    (param : structParam prog prm = true) (typed : ScalarTyped prog vars a prm.ty)
    (runs : StructRuns prog vars env a prm.ty) (n : Nat) (m : Machine) (calls : SafeCalls prog n)
    (frame : ScalarFrame prog m.store vars env) :
    Executes (prepareArg prog (placeRef prog n env) (evalOperand prog n env) (evalResult prog n env ·)
      (fun a => match (generalizing := false) n with
        | 0 => fail .outOfFuel
        | k + 1 => evalResult prog k env a) prm a) m
      (fun p store => PendingAt prog env store prm p ∧ Overwrites env m.store store ∧
        placeLocs [p] = (mutNames [a] [prm]).map (cellOf env) ∧
        (∀ l ∈ pendingTemps [p], m.store.size ≤ l ∧ l < store.size) ∧
        (∀ b r, p ≠ .arg (.tempBack b r))) := by
  obtain ⟨byRef, conv⟩ := passedByValue_struct param
  have notMut : mutNames [a] [prm] = [] := by simp [mutNames, conv]
  rw [notMut]
  have isStruct : ∃ S, prm.ty = .struct S := by
    simp only [structParam, Bool.and_eq_true] at param
    have ty := param.2
    split at ty
    · exact ⟨_, ‹_›⟩
    · cases ty
  by_cases notCons : NotConstruct prog a
  · obtain ⟨S, hS⟩ := isStruct
    rcases typed.valueTy notCons with h | h | h <;> rw [hS] at h <;> cases h
  generalize hty : prm.ty = t at typed runs
  cases typed with
  | @construct S sd args found cons unbound arity _ =>
    have late : Interp.lateCall prog (.call S args) = none := by
      simp [Interp.lateCall, Check.lateGetter_of_none prog (calleeMethod_constructs cons)]
    refine (prepareConstruct conv byRef late ((runs n m calls frame).1)).weaken
      fun p store ⟨s0, v, grown, whole, hp, hs⟩ => ?_
    subst hp hs
    have size : m.store.size ≤ s0.size := grown.size
    refine ⟨⟨conv, rfl, ⟨S, hty⟩, v, by simp, hty ▸ whole⟩, grown.trans (Overwrites.push _ _ _),
      rfl, fun l mem => ?_, by rintro b r ⟨⟩⟩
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
theorem pendingTemps_scalar {prog : Program} {env : Env} {store : Array Value} {prm : Param} {p : Pending}
    (param : scalarParam prm = true) (h : PendingAt prog env store prm p)
    (noBack : ∀ b r, p ≠ .arg (.tempBack b r)) : pendingTemps [p] = [] := by
  match p, h with
  | .arg (.temp _), ⟨_, _, ⟨S, ty⟩, _⟩ =>
    rcases (scalarParam_parts param).2 with t | t <;> rw [ty] at t <;> cases t
  | .arg (.tempBack _ _), _ => exact absurd rfl (noBack _ _)
  | .arg (.value _), _ | .arg (.place _), _ | .copy _, _ | .load _, _ => rfl

/-- Evaluating the arguments of a call to a function whose parameters are
scalars or `read` struct parameters, without reading them, gives for each
parameter an argument of it, after the ones evaluated before, passes by
reference the cells of the variables passed `mut`, in order, puts each
construction into a temporary past every cell of the store it starts
from, each in a cell of its own, and overwrites only scalars in cells of
the variables. -/
theorem evalArgs_typed {prog : Program} {vars : List VarState} {env : Env} :
    ∀ (params : List Param) (args : List Expr) (acc : List Pending) (fuel : Nat) (m : Machine),
      (∀ prm ∈ params, scalarParam prm = true ∨ structParam prog prm = true) →
      args.length = params.length → (∀ a ∈ args, exprShape a = true) →
      (∀ a prm, (a, prm) ∈ args.zip params → ScalarTyped prog vars a prm.ty) →
      (∀ a prm, (a, prm) ∈ args.zip params → prm.conv = .mutable → ∃ x, a = .place (.var x)) →
      (∀ x ∈ mutNames args params, ScalarCheck.PlainVar vars x) →
      (∀ a prm, (a, prm) ∈ args.zip params → TypedRuns prog vars env a prm.ty) →
      SafeCalls prog fuel → ScalarFrame prog m.store vars env →
      Executes (evalArgs prog fuel env params args acc) m (fun ps store => ∃ new,
        ps = acc.reverse ++ new ∧ new.length = params.length ∧
        (∀ prm p, (prm, p) ∈ params.zip new → PendingAt prog env store prm p) ∧
        placeLocs new = (mutNames args params).map (cellOf env) ∧ Overwrites env m.store store ∧
        (pendingTemps new).Nodup ∧ (∀ l ∈ pendingTemps new, m.store.size ≤ l ∧ l < store.size) ∧
        (∀ p ∈ new, ∀ b r, p ≠ .arg (.tempBack b r)))
  | _, _, _, 0, _, _, _, _, _, _, _, _, _, _ => Executes.out _ _
  | [], [], acc, n + 1, m, _, _, _, _, _, _, _, _, _ =>
    RunsAs.executes (argsDone ⟨[], by simp, rfl, by simp, rfl, Overwrites.refl _ _, .nil, by simp [pendingTemps],
      by simp⟩)
  | [], _ :: _, _, _ + 1, _, _, length, _, _, _, _, _, _, _
  | _ :: _, [], _, _ + 1, _, _, length, _, _, _, _, _, _, _ => by
    simp at length
  | prm :: tail, a :: rest, acc, n + 1, m, each, length, shapes, typed, places, plain, runs, calls,
      frame => by
    have split : mutNames (a :: rest) (prm :: tail) = mutNames [a] [prm] ++ mutNames rest tail := by
      simp [mutNames]
    have here : Executes (prepareArg prog (placeRef prog n env) (evalOperand prog n env)
        (evalResult prog n env ·) (fun a => match (generalizing := false) n with
          | 0 => fail .outOfFuel
          | k + 1 => evalResult prog k env a) prm a) m
        (fun p store => PendingAt prog env store prm p ∧ Overwrites env m.store store ∧
          placeLocs [p] = (mutNames [a] [prm]).map (cellOf env) ∧
          (∀ l ∈ pendingTemps [p], m.store.size ≤ l ∧ l < store.size) ∧
          (∀ b r, p ≠ .arg (.tempBack b r))) := by
      rcases each prm (.head _) with param | param
      · have scalar := (scalarParam_parts param).2
        have value : ValueTy prm.ty := by rcases scalar with h | h <;> simp [ValueTy, h]
        exact (prepareArg_scalar param (shapes a (.head _)) (typed a prm (by simp))
          (places a prm (by simp)) (fun conv x eq => plain x (by simp [mutNames, conv, eq]))
          ((runs a prm (by simp)).1 value) n m (calls.mono (Nat.le_succ n))
          frame).weaken fun p store ⟨pending, grown, locs, noBack⟩ =>
            ⟨pending, grown, locs, by simp [pendingTemps_scalar param pending noBack], noBack⟩
      · obtain ⟨S, hS⟩ : ∃ S, prm.ty = .struct S := by
          simp only [structParam, Bool.and_eq_true] at param
          have ty := param.2
          split at ty
          · exact ⟨_, ‹_›⟩
          · cases ty
        exact prepareArg_struct param (typed a prm (by simp)) ((runs a prm (by simp)).2 S hS) n m
          (calls.mono (Nat.le_succ n)) frame
    have noIndex : ∀ q, a = .place q → intElemAt prog env q = false := by
      intro q hq
      have typedA : ScalarTyped prog vars (.place q) prm.ty := hq ▸ typed a prm (by simp)
      generalize hty : prm.ty = t at typedA
      cases q with
      | var x => rfl
      | field p f => rfl
      | transferred p => rfl
      | index p i =>
        cases typedA with
        | field _ _ _ _ typed _ => simp [pathTy] at typed
        | elem found access list _ init _ =>
          obtain ⟨loc, _, lookup, -, -⟩ := frame.lookupList found access list (init trivial)
          simp [intElemAt, Interp.placeTy, lookup, varBinding, list]
    refine RunsAs.executes (argsOrder (P := fun p s =>
        PendingAt prog env s.store prm p ∧ Overwrites env m.store s.store ∧
        placeLocs [p] = (mutNames [a] [prm]).map (cellOf env) ∧
        (∀ l ∈ pendingTemps [p], m.store.size ≤ l ∧ l < s.store.size) ∧
        (∀ b r, p ≠ .arg (.tempBack b r)))
      (here.runs.bind fun p s hp => ?_)
      fun p s ⟨pending, grown, locs, temps, noBackHead⟩ => ?_)
    · rw [intElemArg_eq_pure prog env prm a p noIndex]; exact RunsAs.pure hp
    refine (evalArgs_typed tail rest (p :: acc) n s (fun q mem => each q (.tail _ mem))
      (by simpa using length) (fun b mem => shapes b (.tail _ mem))
      (fun b q mem => typed b q (by simp [mem])) (fun b q mem => places b q (by simp [mem]))
      (fun x mem => plain x (by simp [split, mem])) (fun b q mem => runs b q (by simp [mem])) (calls.mono (Nat.le_succ n))
      (frame.overwrite grown)).runs.weaken ?_
    rintro ps store ⟨new, rfl, len, pendingRest, locsRest, later, nodup, high, noBackTail⟩
    refine ⟨p :: new, by simp, by simp [len], fun q b mem => ?_, ?_, grown.trans later, ?_, ?_,
      fun q mem b r => ?_⟩
    · simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at mem
      rcases mem with ⟨rfl, rfl⟩ | mem
      · exact pending.overwrite later
      · exact pendingRest q b mem
    · rw [placeLocs_cons, locs, locsRest, split, List.map_append]
    · rw [pendingTemps_cons]
      refine List.nodup_append.mpr ⟨?_, nodup, fun l hl l' hl' eq => ?_⟩
      · rcases p with (_ | _ | _ | _) | _ | _ | _ | _ | _ <;> simp [pendingTemps]
      · have := (temps l hl).2
        have := (high l' hl').1
        omega
    · intro l mem
      rw [pendingTemps_cons, List.mem_append] at mem
      rcases mem with mem | mem
      · exact ⟨(temps l mem).1, Nat.lt_of_lt_of_le (temps l mem).2 later.size⟩
      · exact ⟨Nat.le_trans grown.size (high l mem).1, (high l mem).2⟩
    · rcases List.mem_cons.mp mem with rfl | mem
      · exact noBackHead b r
      · exact noBackTail q mem b r

end MojoGrimoire.Soundness
