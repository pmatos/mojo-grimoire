import MojoGrimoireProofs.Soundness.Execution
import MojoGrimoire.Soundness.Statement
import MojoGrimoireProofs.Soundness.ScalarOrder
import MojoGrimoireProofs.Soundness.ScalarBind
import MojoGrimoireProofs.Soundness.StructCall
import MojoGrimoireProofs.Soundness.StructArgs

/-!
A call evaluates its arguments in order and reads them from the store
the last one leaves. It binds scalar values to fresh cells, borrows
distinct caller cells for mutable scalars, and borrows struct values
from temporaries or places in the caller's store. Read-only struct
borrows may overlap. Given safety at smaller fuel, only the mutable
scalars can change among the caller's cells after argument evaluation.
The call returns a value of the declared type or destroys the result
when the call is a statement.
-/

namespace MojoGrimoire.Soundness

variable {building : Bool}
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- Destroying `None` changes nothing. -/
theorem destroy_none (prog : Program) (fuel : Nat) (m : Machine) :
    Executes (destroy prog fuel .none) m (fun _ store => store = m.store) := by
  cases fuel with
  | zero => exact Executes.out _ _
  | succ n =>
    rw [destroy.eq_def]
    change Executes (nested 3 (pure ())) m _
    exact Executes.nested 3 (Executes.pure (a := ()) rfl)

/-- Destroying a value that a function returns changes nothing. -/
theorem destroy_returned {t : Ty} {r : Result} (typed : Returns t r) (prog : Program) (fuel : Nat)
    (m : Machine) : Executes (destroy prog fuel r.owned) m (fun _ store => store = m.store) := by
  obtain ⟨v, rfl, none | scalar⟩ := typed
  · rw [none.1]
    exact destroy_none prog fuel m
  · exact (destroyScalar scalar prog fuel m).executes.weaken fun _ _ h => h.2

/-- The variables of `env` that the arguments `args` pass to the `mut`
parameters among `params`. -/
def mutBindings (env : Env) (args : List Expr) (params : List Param) : Env :=
  env.filter fun b => (mutNames args params).contains b.1

/-- Every variable a call passes `mut` is bound in the caller's frame, in
the cell of the variable it reaches: itself, or the variable a reference
into a whole variable points into. That variable is bound at the root
of its cell, and its access is not `read`. -/
theorem mutNames_root {prog : Program} {vars : List VarState} {env : Env} {store : Array Value}
    {fd : FunDecl} {args : List Expr} (argsRun : ArgsRun prog vars env fd args)
    (frame : ScalarFrame prog store vars env building) {x : Name} (mem : x ∈ mutNames args fd.params) :
    ∃ w loc b, vars.find? (·.name == varRoot vars x) = some w ∧ w.name = varRoot vars x ∧
      env.lookup (varRoot vars x) = some (varBinding loc w) ∧ env.lookup x = some b ∧
      b.ref.loc = loc ∧ w.access ≠ .readOnly := by
  obtain ⟨prm, hp⟩ := mem_mutNames mem
  generalize hty : prm.ty = t
  have typed := argsRun.typed _ _ hp (by
    rintro ⟨-, p, y, v, eq, root, found, read, -⟩
    cases eq
    obtain rfl := Option.some.inj root
    exact canChange_readOnly (argsRun.changeable _ mem _ found) read)
  rw [hty] at typed
  cases typed with
  | var found access scalar =>
    have name : _ = x := eq_of_beq (List.find?_some (p := fun v : VarState => v.name == x) found)
    have root : varRoot vars x = x := ScalarCheck.PlainVar.root fun u seen => by
      rw [found] at seen
      cases seen
      exact access.notAlias
    obtain ⟨loc, w, lookup, -⟩ := frame.lookup (List.mem_of_find?_eq_some found) access scalar
    rw [root]
    exact ⟨_, loc, _, found, name, name ▸ lookup, name ▸ lookup, rfl,
      canChange_readOnly (argsRun.changeable x mem _ found)⟩
  | @refVar _ _ y m sub found access scalar _ =>
    obtain ⟨b, w, bound, origin, root, plain, ty⟩ := frame.refRoot found access
    have nameW : w.name = y := eq_of_beq (List.find?_some (p := fun u : VarState => u.name == y) root)
    obtain ⟨loc, -, held, -⟩ := frame.lookup (List.mem_of_find?_eq_some root) plain (ty ▸ scalar)
    rw [nameW] at held
    have changes := argsRun.changeable x mem _ found
    rw [access, Access.canChange] at changes
    subst changes
    rw [varRoot_alias found access rfl]
    exact ⟨w, loc, b, root, nameW, held, bound, by rw [origin.var_ref held]; rfl,
      canChange_readOnly (frame.positional.rootMutable frame.distinct found access root)⟩
  | field _ _ _ notVar => exact absurd rfl (notVar x)

/-- Every variable a call passes `mut` is bound in the caller's frame. -/
theorem mutNames_bound {prog : Program} {vars : List VarState} {env : Env} {store : Array Value}
    {fd : FunDecl} {args : List Expr} (argsRun : ArgsRun prog vars env fd args)
    (frame : ScalarFrame prog store vars env building) {x : Name} (mem : x ∈ mutNames args fd.params) :
    ∃ b, env.lookup x = some b := by
  obtain ⟨-, -, b, -, -, -, lookup, -⟩ := mutNames_root argsRun frame mem
  exact ⟨b, lookup⟩

/-- The cells that a call passes by reference to `mut` parameters are
pairwise distinct: the variables it passes reach distinct variables,
which may change, and a variable of a frame that may change shares its
cell with no other variable that is no reference. -/
theorem argLocs_nodup {prog : Program} {vars : List VarState} {env : Env} {store : Array Value}
    {fd : FunDecl} {args : List Expr} (argsRun : ArgsRun prog vars env fd args)
    (frame : ScalarFrame prog store vars env building) :
    ((mutNames args fd.params).map (cellOf env)).Nodup := by
  have same : (mutNames args fd.params).map (cellOf env) =
      ((mutNames args fd.params).map (varRoot vars)).map (cellOf env) := by
    rw [List.map_map]
    refine List.map_congr_left fun x hx => ?_
    obtain ⟨w, loc, b, -, -, held, bound, at_, -⟩ := mutNames_root argsRun frame hx
    simp [cellOf, held, bound, at_, varBinding]
  rw [same]
  refine nodup_map_on (fun r hr r' hr' eq => ?_) argsRun.exclusive
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
  obtain ⟨x', hx', rfl⟩ := List.mem_map.mp hr'
  obtain ⟨w, loc, -, fw, nw, held, -, -, writable⟩ := mutNames_root argsRun frame hx
  obtain ⟨w', loc', -, fw', nw', held', -, -, -⟩ := mutNames_root argsRun frame hx'
  simp only [cellOf, held, held', Option.map_some, Option.getD_some] at eq
  by_cases ne : varRoot vars x = varRoot vars x'
  · exact ne
  · exact absurd eq (frame.apart_root (List.mem_of_find?_eq_some fw) (List.mem_of_find?_eq_some fw')
      (by rw [nw, nw']; exact ne) writable (nw ▸ held) (nw' ▸ held') rfl rfl rfl)

/-- The variables a call passes `mut` are variables of the caller. -/
theorem mutBindings_sub (env : Env) (args : List Expr) (params : List Param) :
    ∀ b ∈ mutBindings env args params, b ∈ env :=
  fun _ mem => (List.mem_filter.mp mem).1

/-- The body-entering step of evaluation. At every positive call
budget admitted by the context, the call gives a result meeting
`returns` and respects the caller's field permissions. -/
def CallRunsAt (prog : Program) (ctx : EvalContext prog) (vars : List VarState) (env : Env)
    (f : Name) (args : List Expr) (returns : Result → Prop) : Prop :=
  ∀ ⦃building : Bool⦄ (n : Nat) (m : Machine), ctx.ready (n + 1) →
    ScalarFrameAt ctx.parts prog m.store vars env building →
    Executes (evalCall prog (n + 1) env (.call f args) [] [] [] false) m
      (fun r store => returns r ∧ OverwritesAt ctx.fields env m.store store)

/-- Evaluating a call as a result charges one step before the call
itself. The same rule handles functions and both kinds of construction. -/
theorem evalResult_call {prog env f args fuel m post}
    (step : ∀ n, n + 1 < fuel → Executes (evalCall prog (n + 1) env (.call f args) [] [] [] false) m post) :
    ∀ k ≤ fuel, Executes (evalResult prog k env (.call f args)) m post
  | 0, _ => Executes.out _ _
  | 1, _ => constructResult (by rw [evalCall]; exact Executes.out _ _)
  | n + 2, le => constructResult (step n le)

end MojoGrimoire.Soundness
