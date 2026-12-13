import MojoGrimoireProofs.Check.KeepNames

/-!
In a function with no origin, checking a statement of plain operands
keeps the record of every variable it does not write: it may add
variables before the others, but none of that name, and it keeps the
names of the others. A scope keeps the record and the names of all the
variables, since it removes the variables it adds. The drops proof of
#34 step 5 (`34-5d-drops`) and #35 step 3 use `checkScope_keeps` and
`settles_cons` as they are. They are to extend `plainStmt` and
`checkStmt_settles` to the statements they admit that are not plain yet,
such as moves, method calls and field writes.
-/

namespace MojoGrimoire.Check.Untouched

open MojoGrimoire.Core ElaborationFrame CallInput TypeCleanup

mutual
/-- The statements whose operands are plain: an expression statement, a
`print`, a `return`, a declaration with a plain initializer or a literal
of plain elements, an assignment of a variable, and a conditional and a
loop of plain statements. -/
def plainStmt : Stmt → Bool
  | .pass => true
  | .expr e => plainExpr e
  | .print args => plainArgs args
  | .ret none => true
  | .ret (some e) => plainExpr e
  | .decl _ _ init => plainInit init
  | .assign (.var _) e => plainExpr e
  | .ifElse c yes no => plainExpr c && plainBlock yes && plainBlock no
  | .whileLoop c body => plainExpr c && plainBlock body
  | _ => false

/-- A block of plain statements. -/
def plainBlock : List Stmt → Bool
  | [] => true
  | s :: rest => plainStmt s && plainBlock rest
end

mutual
/-- A plain statement holds no `break` or `continue`. -/
theorem plainStmt_ownExits : (s : Stmt) → plainStmt s = true → Stmt.ownExits s = false
  | .ifElse _ yes no, h => by
    simp only [plainStmt, Bool.and_eq_true] at h
    simp [Stmt.ownExits, plainBlock_ownExits yes h.1.2, plainBlock_ownExits no h.2]
  | .loopExit _, h => by simp [plainStmt] at h
  | .pass, _ | .expr _, _ | .ret _, _ | .decl .., _ | .assign .., _ | .print _, _
  | .whileLoop .., _ | .refDecl .., _ | .discard _, _ | .drop _, _ | .dropIfPresent _, _ => rfl

/-- A plain block holds no `break` or `continue`. -/
theorem plainBlock_ownExits : (b : List Stmt) → plainBlock b = true → blockOwnExits b = false
  | [], _ => rfl
  | s :: rest, h => by
    obtain ⟨hs, hr⟩ := Bool.and_eq_true_iff.mp h
    simp [blockOwnExits, plainStmt_ownExits s hs, plainBlock_ownExits rest hr]
end

/-- Whether a `return` of the function `sig` assigns its value to `self`. -/
def returnsSelf (sig : FunDecl) : Bool :=
  sig.result == .noneType && sig.params.head?.any (·.conv == .out)

mutual
/-- The variables whose record checking the plain statement `s` of the
function `sig` may change: the one it declares or assigns, the one a
`return` moves out, `self` when a `return` assigns it, and those of its
blocks. A plain call may still write, as it runs, a variable passed to a
`mut` parameter. -/
def stmtWrites (sig : FunDecl) : Stmt → List Name
  | .decl y .. => [y]
  | .assign p _ => [(splitPlace p).1]
  | .ret (some e) => (if returnsSelf sig then ["self"] else []) ++
      match e with
      | .place (.var y) => [y]
      | _ => []
  | .ifElse _ yes no => blockWrites sig yes ++ blockWrites sig no
  | .whileLoop _ body => blockWrites sig body
  | _ => []

/-- The variables whose record checking a plain block may change. -/
def blockWrites (sig : FunDecl) : List Stmt → List Name
  | [] => []
  | s :: rest => stmtWrites sig s ++ blockWrites sig rest
end

theorem stmt_decl_settles (prog : Program) (sig : FunDecl) {x y : Name} {t : Ty} {init : Option Expr}
    (plain : plainInit init = true) (other : y ≠ x) : Settles x (checkStmt prog sig (.decl y t init)) := by
  intro s a out run
  simp only [checkStmt] at run
  by_cases discard : y = "_"
  · subst discard
    simp only [checkSimple, beq_self_eq_true, ↓reduceIte] at run
    have same := (checkDiscardDecl_vars prog t plain).vars s out a run
    exact ⟨by simp [visible, same], [], by simp [same], by simp⟩
  rw [checkSimple_decl prog sig y t init discard] at run
  unfold checkDecl at run
  obtain ⟨_, mid, declared, run⟩ := bind_success run
  have same := (checkDeclInput_vars prog y t plain).vars _ _ _ declared
  cases run
  refine ⟨?_, [y], ?_, fun mem => other (List.mem_singleton.mp mem).symm⟩
  · simp [visible, same, other]
  · simp [same]

mutual
theorem checkStmt_settles (prog : Program) (sig : FunDecl) (noOrigin : sig.origin = none) (x : Name) :
    (st : Stmt) → plainStmt st = true → x ∉ stmtWrites sig st → Settles x (checkStmt prog sig st)
  | .pass, _, _ => by
    simp only [checkStmt, checkSimple]
    exact Steady.settles (Preserves.pure _)
  | .expr e, plain, _ => by
    rw [checkStmt_expr]
    exact ((checkSimple_expr_vars prog sig plain).steady x).settles
  | .print args, plain, _ => by
    simp only [checkStmt]
    exact ((checkSimple_print_vars prog sig plain).steady x).settles
  | .ret value, plain, absent => by
    simp only [checkStmt]
    refine (checkSimple_ret_steady prog sig noOrigin ?_ ?_ ?_).settles
    · cases value <;> simp_all [plainStmt]
    · intro y eq
      subst eq
      intro same
      subst same
      simp [stmtWrites] at absent
    · intro some present self
      subst self
      cases value with
      | none => simp at present
      | some e => simp_all [stmtWrites, returnsSelf]
  | .decl y t init, plain, absent =>
    stmt_decl_settles prog sig plain fun same => absent (by simp [stmtWrites, same])
  | .assign (.var y) e, plain, absent => by
    simp only [checkStmt, checkSimple]
    exact (checkAssign_steady prog plain fun same => absent (by simp [stmtWrites, splitPlace, same])).settles
  | .ifElse c yes no, plain, absent => by
    simp only [plainStmt, Bool.and_eq_true] at plain
    simp only [stmtWrites, List.mem_append, not_or] at absent
    exact checkIf_settles prog sig plain.1.1
      (checkScope_keeps prog sig (checkBlock_settles prog sig noOrigin x yes plain.1.2 absent.1))
      (checkScope_keeps prog sig (checkBlock_settles prog sig noOrigin x no plain.2 absent.2))
  | .whileLoop c body, plain, absent => by
    simp only [plainStmt, Bool.and_eq_true] at plain
    simp only [stmtWrites] at absent
    exact checkWhile_settles prog sig plain.1 (plainBlock_ownExits body plain.2)
      (checkScope_keeps prog sig (checkBlock_settles prog sig noOrigin x body plain.2 absent))
  | .assign (.field ..) _, plain, _ | .assign (.index ..) _, plain, _
  | .assign (.transferred _) _, plain, _ | .refDecl .., plain, _ | .discard _, plain, _
  | .dropIfPresent _, plain, _ | .drop _, plain, _ | .loopExit _, plain, _ => by simp [plainStmt] at plain

theorem checkBlock_settles (prog : Program) (sig : FunDecl) (noOrigin : sig.origin = none) (x : Name) :
    (b : List Stmt) → plainBlock b = true → x ∉ blockWrites sig b → Settles x (checkBlock prog sig b)
  | [], _, _ => by
    simp only [checkBlock]
    exact Steady.settles (Preserves.pure _)
  | st :: rest, plain, absent => by
    simp only [plainBlock, Bool.and_eq_true] at plain
    simp only [blockWrites, List.mem_append, not_or] at absent
    exact settles_cons prog sig (checkStmt_settles prog sig noOrigin x st plain.1 absent.1)
      (checkBlock_settles prog sig noOrigin x rest plain.2 absent.2)
end

/-- A scope of plain statements keeps the record of every variable that
it does not write, and the names of all the variables. -/
theorem checkScope_plain (prog : Program) (sig : FunDecl) (noOrigin : sig.origin = none) {x : Name}
    {b : List Stmt} (plain : plainBlock b = true) (absent : x ∉ blockWrites sig b) :
    ScopeKeeps x (checkScope prog sig b) :=
  checkScope_keeps prog sig (checkBlock_settles prog sig noOrigin x b plain absent)

end MojoGrimoire.Check.Untouched
