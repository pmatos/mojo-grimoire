import MojoGrimoireProofs.Check.KeepSimple

/-!
What a statement and a scope keep of the variables. A statement settles a
variable `x` if it keeps the record of `x` and only adds variables before
the others, none named `x`. A scope keeps the record of `x` and the names
of all the variables if its block settles `x`, since the scope removes the
variables it adds. A conditional and a loop settle `x` if their scopes
keep it.
The drops proof of #34 step 5 (`34-5d-drops`) and #35 step 3 are to
build on this module once they extend the statement induction of
`MojoGrimoire.Check.KeepBlock` to the statements they admit that are not
plain yet, such as moves, method calls and field writes.
-/

namespace MojoGrimoire.Check.Untouched

open MojoGrimoire.Core ElaborationFrame CallInput TypeCleanup

theorem settles_cons (prog : Program) (sig : FunDecl) {x : Name} {st : Stmt} {rest : List Stmt}
    (first : Settles x (checkStmt prog sig st)) (tail : Settles x (checkBlock prog sig rest)) :
    Settles x (checkBlock prog sig (st :: rest)) := by
  intro s a out run
  simp only [checkBlock] at run
  obtain ⟨_, _, cleared, run⟩ := bind_success run
  cases cleared
  obtain ⟨_, mid, ran, run⟩ := bind_success run
  obtain ⟨midVisible, new, midNames, absent⟩ := first _ _ _ ran
  obtain ⟨outVisible, more, outNames, missing⟩ := tail _ _ _ run
  refine ⟨outVisible.trans midVisible, more ++ new, ?_, ?_⟩
  · rw [outNames, midNames, List.append_assoc]
  · simp [absent, missing]

theorem endScope_vars (prog : Program) (n : Nat) (s out : State) (a : Unit)
    (run : (endScope prog n).run s = .ok (a, out)) : out.vars = s.vars.drop (s.vars.length - n) := by
  unfold endScope at run
  obtain ⟨_, _, got, run⟩ := bind_success run
  cases got
  dsimp only at run
  split at run
  · obtain ⟨_, mid, ends, run⟩ := bind_success run
    have same : mid = s := by
      refine (?ended : ReadOnly _) _ _ _ ends
      keep_steps
    subst same
    cases run
    rfl
  · cases run
    rfl

/-- A scope whose block settles `x` keeps it, and the names of all the variables. -/
theorem checkScope_keeps (prog : Program) (sig : FunDecl) {x : Name} {b : List Stmt}
    (body : Settles x (checkBlock prog sig b)) : ScopeKeeps x (checkScope prog sig b) := by
  intro s a out run
  simp only [checkScope] at run
  obtain ⟨_, _, got, run⟩ := bind_success run
  cases got
  obtain ⟨_, mid, ran, run⟩ := bind_success run
  obtain ⟨same, new, named, absent⟩ := body _ _ _ ran
  have len : mid.vars.length - s.vars.length = new.length := by
    have lengths := congrArg List.length named
    simp only [List.length_map, List.length_append] at lengths
    omega
  have dropped := drop_new new mid.vars _ named absent
  have outVars := endScope_vars prog _ _ _ _ run
  rw [len] at outVars
  refine ⟨?_, ?_⟩
  · show out.vars.find? _ = s.vars.find? _
    rw [outVars, dropped.2]
    exact same
  · rw [outVars, dropped.1]

theorem checkCond_vars (prog : Program) {c : Expr} (plain : plainExpr c = true) :
    SameVars (checkCond prog c) := by
  obtain ⟨_, _, _, _, _⟩ := exprKept prog c plain
  unfold checkCond checkExpr
  keep_steps

theorem checkIf_settles (prog : Program) (sig : FunDecl) {x : Name} {c : Expr} {yes no : List Stmt}
    (plain : plainExpr c = true) (yesKeeps : ScopeKeeps x (checkScope prog sig yes))
    (noKeeps : ScopeKeeps x (checkScope prog sig no)) :
    Settles x (checkStmt prog sig (.ifElse c yes no)) := by
  have test := (checkCond_vars prog plain).vars
  have keeps := checkIf_keeps_visible prog sig c yes no x
    (fun s a t run => by simp only [visible, test s t a run]) yesKeeps.keeps noKeeps.keeps
    fun _ _ _ _ same yesRan noRan => by
      rw [(yesKeeps _ _ _ yesRan).2, (noKeeps _ _ _ noRan).2, same]
  intro s a out run
  refine ⟨keeps s a out run, [], ?_, by simp⟩
  rw [List.nil_append]
  have getState (s : State) : (get : CheckM State).run s = .ok (s, s) := rfl
  have restore (a b : State) : (restoreKeeping a).run b =
      .ok ((), {a with events := b.events, breaks := b.breaks, continues := b.continues}) := rfl
  rw [checkStmt] at run
  obtain ⟨_, afterTest, testRan, rest⟩ := bind_success run
  rw [bind_value (getState afterTest)] at rest
  obtain ⟨⟨⟩, afterYes, yesRan, rest⟩ := bind_success rest
  rw [bind_value (getState afterYes), bind_value (restore afterTest afterYes)] at rest
  obtain ⟨⟨⟩, afterNo, noRan, rest⟩ := bind_success rest
  rw [bind_value (getState afterNo), restore] at rest
  cases rest
  have yesNames := (yesKeeps _ _ _ yesRan).2
  have noNames := (noKeeps _ _ _ noRan).2
  show (joinStates afterYes afterNo).vars.map VarState.name = s.vars.map VarState.name
  rw [joinStates_names (yesNames.trans noNames.symm), yesNames, test _ _ _ testRan]

theorem checkWhile_settles (prog : Program) (sig : FunDecl) {x : Name} {c : Expr} {body : List Stmt}
    (plain : plainExpr c = true) (free : blockOwnExits body = false)
    (bodyKeeps : ScopeKeeps x (checkScope prog sig body)) :
    Settles x (checkStmt prog sig (.whileLoop c body)) := by
  have test := (checkCond_vars prog plain).vars
  have keeps := checkWhile_keeps_visible prog sig c body x free
    (fun s a t run => by simp only [visible, test s t a run]) bodyKeeps.keeps
    (fun a b run => (congrArg (List.map VarState.name) (test a b _ run)).symm)
    (fun a b run => (bodyKeeps a _ b run).2.symm)
  intro s a out run
  refine ⟨keeps s a out run, [], ?_, by simp⟩
  rw [List.nil_append]
  have getState (s : State) : (get : CheckM State).run s = .ok (s, s) := rfl
  have setState (a b : State) : (set a : CheckM PUnit).run b = .ok (.unit, a) := rfl
  rw [checkStmt, ite_eq_right_of_eq_false _ _ (show (blockOwnExits body = true) = False by simp [free]),
    bind_value (getState s)] at run
  obtain ⟨⟨⟩, afterTest, testRan, rest⟩ := bind_success run
  rw [bind_value (getState afterTest)] at rest
  obtain ⟨⟨⟩, afterBody, bodyRan, rest⟩ := bind_success rest
  rw [bind_value (getState afterBody)] at rest
  obtain ⟨⟨⟩, afterCheck, loopRan, rest⟩ := bind_success rest
  have same : afterCheck = afterBody := checkLoop_readonly _ _ _ _ _ loopRan
  subst same
  have testSame := test _ _ _ testRan
  have bodyNames := (bodyKeeps _ _ _ bodyRan).2
  let head : State := { s with
    vars := s.vars.zipWith joinMay afterCheck.vars
    stale := union s.stale afterCheck.stale
    interior := union s.interior afterCheck.interior }
  dsimp only at rest
  split at rest
  · rw [bind_value (setState head afterCheck)] at rest
    obtain ⟨_, again, againRan, rest⟩ := bind_success rest
    rw [bind_value (getState again)] at rest
    obtain ⟨⟨⟩, later, laterRan, rest⟩ := bind_success rest
    rw [bind_value (getState later), bind_value (setState _ later)] at rest
    cases rest
    have laterNames := (bodyKeeps _ _ _ laterRan).2
    have headNames : again.vars.map VarState.name = s.vars.map VarState.name := by
      rw [test _ _ _ againRan]
      refine zipWith_names (fun _ _ => ?_) s.vars afterCheck.vars (by rw [bodyNames, testSame])
      rfl
    show (if later.live then {again with vars := again.vars.zipWith joinMay later.vars}
      else again).vars.map VarState.name = _
    split
    · refine (zipWith_names (fun _ _ => ?_) _ _ laterNames.symm).trans headNames
      rfl
    · exact headNames
  · rw [bind_value (setState afterTest afterCheck)] at rest
    cases rest
    exact congrArg _ testSame

end MojoGrimoire.Check.Untouched
