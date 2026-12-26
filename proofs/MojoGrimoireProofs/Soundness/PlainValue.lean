import MojoGrimoireProofs.Soundness.ListValue
import MojoGrimoireProofs.Soundness.LoadFirst
import MojoGrimoireProofs.Soundness.StructRead

/-!
Values that a declaration, an assignment or a list literal takes as the
program writes them. Elaboration adds the places that die with a value, and
leaves some copies out; a value it left alone is evaluated the same way
wherever it goes, and arrives there with no move.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- The expression `e` is as the program writes it: no place dies with it,
and it takes no value out of a place. -/
structure PlainValue (e : Expr) : Prop where
  kept : ∀ op pre early post, e ≠ .withDrops op pre early post
  takes : takesValue e = false

/-- The expression `e` is no list literal. -/
def NoLiteral (e : Expr) : Prop := ∀ t es, e ≠ .list t es

/-- No copy of a value that the program writes is left out. -/
theorem PlainValue.unmade {e : Expr} (plain : PlainValue e) (y : Place) : e.unmade? y = none := by
  unfold Expr.unmade?
  split
  · exact absurd rfl (plain.kept _ _ _ _)
  · exact absurd rfl (plain.kept _ _ _ _)
  · rfl

/-- A declaration of a value that the program writes runs as written. -/
theorem PlainValue.decl {e : Expr} (plain : PlainValue e) (x : Name) (t : Ty) :
    (Stmt.decl x t (some e)).unmade? = none := by
  simp [Stmt.unmade?, plain.unmade]

/-- An assignment of a value that the program writes runs as written. -/
theorem PlainValue.assign {e : Expr} (plain : PlainValue e) (p : Place) :
    (Stmt.assign p e).unmade? = none := by
  simp [Stmt.unmade?, plain.unmade]

/-- An expression with no places that die with it, and no literal, stays
one when a copy it names is recognized. -/
theorem kept_copy (prog : Program) (env : Env) {e : Expr} (kept : ∀ op pre early post, e ≠ .withDrops op pre early post)
    (single : NoLiteral e) :
    (∀ op pre early post, explicitBuiltinCopy prog env e ≠ .withDrops op pre early post) ∧
      NoLiteral (explicitBuiltinCopy prog env e) := by
  have either : (∃ p, explicitBuiltinCopy prog env e = .copy p) ∨ explicitBuiltinCopy prog env e = e := by
    unfold explicitBuiltinCopy
    split
    · split
      · exact .inr rfl
      · dsimp only
        generalize (!(_ : Bool) && _) = c
        cases c
        · exact .inr rfl
        · exact .inl ⟨_, rfl⟩
    · right
      unfold Expr.asTransfer
      split <;> first | exact absurd rfl (kept _ _ _ _) | rfl
  rcases either with ⟨p, eq⟩ | eq <;> rw [eq]
  · exact ⟨nofun, nofun⟩
  · exact ⟨kept, single⟩

/-- A value or a result that is no literal is evaluated the same way where a
literal would be built at once. -/
theorem standing_same (prog : Program) (env : Env) : ∀ (n : Nat) (e : Expr),
    (∀ op pre early post, e ≠ .withDrops op pre early post) → NoLiteral e →
      evalExpr prog n env e true = evalExpr prog n env e ∧
        evalResult prog n env e false true = evalResult prog n env e := by
  intro n
  induction n with
  | zero => exact fun _ _ _ => ⟨rfl, rfl⟩
  | succ n ih =>
    intro e kept single
    obtain ⟨kept, single⟩ := kept_copy prog env kept single
    constructor
    · simp only [evalExpr]
      generalize explicitBuiltinCopy prog env e = e at kept single
      have again := (ih e kept single).2
      cases e with
      | withDrops op pre early post => exact absurd rfl (kept _ _ _ _)
      | list t es => exact absurd rfl (single _ _)
      | unary op a => cases op <;> rfl
      | binary op a b => cases op <;> rfl
      | listInit t es => rcases es with _ | ⟨_, _ | _⟩ <;> first | with_reducible rfl | simp only [again] | rfl
      | _ => first | with_reducible rfl | simp only [again] | rfl
    · simp only [evalResult]
      generalize explicitBuiltinCopy prog env e = e at kept single
      have again := (ih e kept single).1
      cases e with
      | withDrops op pre early post => exact absurd rfl (kept _ _ _ _)
      | list t es => exact absurd rfl (single _ _)
      | listInit t es => rcases es with _ | ⟨_, _ | _⟩ <;> first | with_reducible rfl | simp only [again] | rfl
      | _ => first | with_reducible rfl | simp only [again] | rfl

/-- A value that is no literal is evaluated the same way where a literal
would be built at once. -/
theorem PlainValue.standing {e : Expr} (plain : PlainValue e) (single : NoLiteral e) (prog : Program) (n : Nat) (env : Env) :
    evalExpr prog n env e true = evalExpr prog n env e :=
  (standing_same prog env n e plain.kept single).1

/-- Moving a scalar gives the scalar, whatever move initializers the
program declares. -/
theorem movedScalar {t : Ty} {w : Value} (typed : ScalarValue t w) (prog : Program) (fuel : Nat) (ev : Evaluators)
    (u : Option Ty) (m : Machine) : ReadOnly (moved prog fuel ev u w) m w := by
  unfold moved
  split
  · cases fuel <;> cases typed <;> exact ReadOnly.pure _ _
  · exact ReadOnly.pure _ _

/-- A value that the program writes reaches its destination as it is. -/
theorem PlainValue.moved {e : Expr} (plain : PlainValue e) (prog : Program) (fuel : Nat) (ev : Evaluators) (env : Env) (v : Value) :
    movedFrom prog fuel ev env e v = pure v := by
  simp [movedFrom, plain.takes]

/-- A value that the program writes reaches the variable declared with it as it is. -/
theorem PlainValue.bound {e : Expr} (plain : PlainValue e) (prog : Program) (fuel : Nat) (ev : Evaluators) (env : Env)
    (x : Name) (v : Value) : Interp.bound prog fuel ev env x e v = pure v := by
  have made : e.isMovedIn = false := by
    unfold Expr.isMovedIn
    split <;> first | rfl | exact absurd rfl (plain.kept _ _ _ _)
  simp only [Interp.bound, plain.moved, made, Bool.false_eq_true, ite_false, ite_self]

/-- Stores the value `v` into `r`, then destroys with `destroy` the value
that `r` held, if any, unless its end runs nothing in memory with addresses. -/
def storeInto (destroy : Value → EvalM Unit) (v : Value) (r : Ref) : EvalM Unit := do
  let old ← inspectRef r
  writeRef r v.narrow
  unless old.empty || (← keepsBytes r old) do destroy old

/-- No struct of a program of plain structs declares a move initializer. -/
theorem noMoves {prog : Program} (structs : PlainStructs prog) : ownsInits prog false = false := by
  simp only [ownsInits, declaresInit, Bool.false_eq_true, ite_false, List.any_eq_false]
  intro sd mem
  simp [(structs.noInits sd mem).2]

/-- Without a move initializer, a value that an assignment stores stays as it
is. -/
theorem storeMoved_plain {prog : Program} (structs : PlainStructs prog) (n : Nat) (ev : Evaluators) (env : Env)
    (p : Place) (e : Expr) : storeMoved prog n ev env p e = storeInto ev.destroy := by
  funext v r
  simp [storeMoved, storeInto, noMoves structs]

/-- Without a move initializer, `p = p` takes the value out of `p` and puts it
back. -/
theorem storeSelf_plain {prog : Program} (structs : PlainStructs prog) (n : Nat) (ev : Evaluators) (env : Env) (p : Place) :
    storeSelf prog n ev env p = (do let r ← ev.placeRef p; writeRef r (← take r)) := by
  simp [storeSelf, moved, noMoves structs]

/-- A value that the program writes is assigned to itself only as a variable
or a field. -/
theorem PlainValue.self {e : Expr} (plain : PlainValue e) {p : Place} (self : assignsSelf p e = true) :
    e = .place p ∧ splitPlace.indexed p = false := by
  unfold assignsSelf at self
  split at self
  · exact absurd rfl (plain.kept _ _ _ _)
  · simp only [Bool.and_eq_true, Bool.not_eq_true'] at self
    exact ⟨by rw [(Place.beq_iff _ _).mp self.1], self.2⟩
  · have := plain.takes
    simp [takesValue, Expr.asTransfer] at this
  · cases self

/-- The evaluators destroy a value as `destroy` does at some fuel. -/
theorem evaluators_destroy (prog : Program) (n : Nat) (env : Env) :
    ∃ k, (evaluators prog n env).destroy = destroy prog k := by
  cases n with
  | zero => exact ⟨0, by funext v; simp [evaluators, Evaluators.outOfFuel, destroy]⟩
  | succ n => exact ⟨n, by simp [evaluators]⟩

/-- An assignment of a value that the program writes, other than of a place
to itself, evaluates it and stores it. -/
theorem execStmt_assign {prog : Program} {n : Nat} {refs : Bool} {env : Env} {p : Place} {e : Expr} (plain : PlainValue e)
    (structs : PlainStructs prog) (other : assignsSelf p e = false) :
    ∃ k, execStmt prog (n + 1) refs env (.assign p e) =
      nested 1 (assignTo prog env (placeRef prog n env) (evalOperand prog n env) (loadOperand prog n env)
        (evalExpr prog n env) (evalExpr prog n env · true) (loadGetter prog n env) (storeInto (destroy prog k)) p e >>=
          fun _ => pure env) := by
  obtain ⟨k, same⟩ := evaluators_destroy prog n env
  refine ⟨k, ?_⟩
  rw [execStmt, plain.assign p]
  simp only [other, storeMoved_plain structs, same, Bool.false_eq_true, ite_false]

/-- An assignment of a place to itself takes its value out and puts it back. -/
theorem execStmt_self {prog : Program} {n : Nat} {refs : Bool} {env : Env} {p : Place} {e : Expr} (plain : PlainValue e)
    (structs : PlainStructs prog) (self : assignsSelf p e = true) :
    ∃ k, execStmt prog (n + 1) refs env (.assign p e) =
      nested 1 (placeRef prog k env p >>= fun r => (do writeRef r (← take r)) >>= fun _ => pure env) := by
  obtain ⟨k, same⟩ : ∃ k, (evaluators prog n env).placeRef = placeRef prog k env := by
    cases n with
    | zero => exact ⟨0, by funext p; simp [evaluators, Evaluators.outOfFuel, placeRef]⟩
    | succ n => exact ⟨n, by simp [evaluators]⟩
  refine ⟨k, ?_⟩
  rw [execStmt, plain.assign p]
  simp only [self, storeSelf_plain structs, same, ite_true, bind_assoc]

end MojoGrimoire.Soundness
