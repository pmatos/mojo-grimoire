import MojoGrimoireProofs.Soundness.RefRead
import MojoGrimoireProofs.Soundness.RefAssignScalar
import MojoGrimoireProofs.Soundness.ScalarSimple
import MojoGrimoireProofs.Soundness.ScalarControlEffect

/-!
A write through a reference to an `Int` or a `Bool`, `r = e`, in the
scalar frame. The reference is bound into a whole variable `y` (`RefRoot`).
Where `y` is initialized, the write evaluates `e`, which may change the
scalars of the variables in scope, and overwrites `y`'s cell with a scalar
of the reference's type (`execRefAssign`). The variables in scope, their
bindings and their checker states stay as they were, and the store
changes only in cells of the variables in scope (`RunsStmt.refAssign`).
The check of `r = e` records a change only, and finds `y` initialized
where ownership is validated (`refAssign_scalar`), so the statement keeps
the frame's shape and writes no variable that the checker tracks: `y`
stays initialized, as it was (`checkedRefAssignStmt`).
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp
open ScalarCheck

/-- Overwriting a cell that a variable of `env` names, holding a scalar,
with a scalar of the same type overwrites the store for `env`. -/
theorem Overwrites.setCell {env : Env} {store : Array Value} {loc : Nat} {t : Ty} {w w' : Value}
    (inside : ∃ b ∈ named env, b.2.ref.loc = loc) (slot : store[loc]? = some w) (typed : ScalarValue t w)
    (typed' : ScalarValue t w') : Overwrites env store (store.set! loc w') := by
  have lt : loc < store.size := (getElem?_eq_some_iff.mp slot).choose
  refine ⟨by simp, fun i _ => ?_⟩
  by_cases same : i = loc
  · subst same
    exact .inr ⟨inside, .inl ⟨t, w, w', slot, by simp [lt], typed, typed'⟩⟩
  · exact .inl (by simp [Array.set!, Array.getElem?_setIfInBounds_ne (Ne.symm same)])

/-- *Writing through a reference in the frame.* Let `x` be a reference to
an `Int` or a `Bool` into a whole variable `y` that is initialized, and let
`e` have the reference's type. Then `x = e` keeps the variables in scope
and their checker states, and changes only cells of the variables in
scope. -/
theorem RunsStmt.refAssign {prog : Program} {res : Ty} {vars : List VarState} {x y : Name} {v : VarState}
    {ss : List Shape} {m : Bool} {e : Expr} (found : vars.find? (·.name == x) = some v)
    (access : v.access = .alias [.var y] ss m false) (scalar : v.ty = .int ∨ v.ty = .bool)
    (init : ∀ w, vars.find? (·.name == y) = some w → initialized w.uninit [] = true)
    (typed : ScalarTyped prog vars e v.ty) :
    RunsStmt prog res vars vars true (.assign (.var x) e) := by
  apply RunsStmt.ofExec
  intro fuel env mach calls frame
  obtain ⟨b, w, bound, origin, root, plain, ty⟩ := frame.refRoot found access
  have nameW : w.name = y := eq_of_beq (List.find?_some (p := fun u : VarState => u.name == y) root)
  have nameV : v.name = x := eq_of_beq (List.find?_some (p := fun u : VarState => u.name == x) found)
  obtain ⟨loc, cell, ⟨_, held⟩, slot, ok⟩ := frame.lookup (List.mem_of_find?_eq_some root) plain (ty ▸ scalar)
  have inside : ∃ b ∈ named env, b.2.ref.loc = loc :=
    ⟨_, frame.bound (List.mem_of_find?_eq_some root) held, rfl⟩
  rw [nameW] at held
  have notPlain : ¬ ScalarAccess v.access := fun h => h.notAlias _ _ _ _ access
  obtain ⟨b', bound', -, -, alias⟩ := frame.refBindings v (List.mem_of_find?_eq_some found) notPlain
  rw [nameV, bound] at bound'
  cases bound'
  have cellTyped : ScalarValue v.ty cell := ty ▸ (ok.full (init w root)).toScalar (ty ▸ scalar)
  have value : ValueTy v.ty := by rcases scalar with h | h <;> simp [ValueTy, h]
  have plainE := typed.plain
  apply (execRefAssign bound alias origin held rfl slot cellTyped plainE.1 frame.structs
    (fun n le => plainE.1.standing plainE.2 prog n env ▸ (frame.eval (calls.mono le) typed value).value) false).weaken
  rintro _ _ ⟨rfl, mid, w', grown, typed', rfl⟩
  obtain ⟨now, prior, hold⟩ := grown.scalar slot cellTyped
  have over := grown.trans (Overwrites.setCell inside prior hold typed')
  exact ScopePost.same (frame.overwrite over) rfl (Confined.ofOverwrites over)

/-- The check of `x = e` fails where no variable is named `x`. -/
theorem assignVar_found {prog : Program} {s out : Check.State} {x : Name} {e : Expr}
    (ok : (checkAssign prog (.var x) e).run s = .ok ((), out)) :
    ∃ v, s.vars.find? (·.name == x) = some v := by
  cases found : s.vars.find? (·.name == x) with
  | some v => exact ⟨v, rfl⟩
  | none =>
    exfalso
    rw [Check.checkAssign_eq] at ok
    have range : rangeIndexBase prog (.var x) = pure none := rfl
    have indices : bareIntElemIndices prog (.var x) = pure (.var x) := rfl
    simp only [Check.rejectSubscriptTarget_var prog x, rejectSetterOnly, valueSubscript, range, indices,
      indicesOf_var, pure_bind] at ok
    have run := ScalarAssign.declarationPrefix x e _ ok
    have marked : mark.run s = .ok (s.changes.length, s) := rfl
    rw [bindOk _ marked, bindOk _ marked] at run
    have find : (findVar x).run s = .ok (s.vars.find? (·.name == x), s) := rfl
    obtain ⟨v, _, got, _⟩ := Check.CallInput.bind_success run
    unfold lookup at got
    rw [bindOk _ find, found] at got
    contradiction

/-- An accepted `r = e`, with `r` a reference of the function and `e` a
scalar operand of the grammar, runs where the checker validates
ownership, keeps the variables in scope and their states, and preserves
reachability, the phase and which checks are on. -/
theorem checkedRefAssignStmt {L R : List Name} {P : List (Name × Ty)} {prog : Program} {sig : FunDecl}
    {res : Ty} {s s' : Check.State} {x : Name} {e : Expr} (mode : ScalarMode s)
    (fragment : OpFunctions prog) (locals : ScalarVars L R P s.vars) (inR : x ∈ R)
    (h : opExpr prog P e = true) (avoid : opListUses prog L R e = true)
    (ok : (checkSimple prog sig (.assign (.var x) e)).run s = .ok ((), s')) :
    CheckedScalarStmt prog L R P res (.assign (.var x) e) s s' := by
  unfold checkSimple at ok
  obtain ⟨v, found⟩ := assignVar_found ok
  have name : v.name = x := eq_of_beq (List.find?_some (p := fun u : VarState => u.name == x) found)
  rcases locals.access v (List.mem_of_find?_eq_some found) with ⟨-, notR, -⟩ | ⟨-, -, -, scalar, y, m, ss, access, -⟩
  · exact absurd (name ▸ inR) notR
  obtain ⟨state, typed, init⟩ := refAssign_scalar mode fragment locals found access h avoid ok
  rw [state]
  refine .ofScope locals rfl (fun strict => ?_) ((ScalarChanges.unchanged _).congr fun z => ?_) rfl rfl rfl
  · refine RunsStmt.refAssign found access scalar (fun w root => ?_) (typed.strict strict)
    obtain ⟨w', root', full⟩ := init (by rw [state]; exact strict.1) (by rw [state]; exact strict.2)
    rw [root] at root'
    cases root'
    exact full
  · simp [scalarWrites, inR]

end MojoGrimoire.Soundness
