import MojoGrimoireProofs.Soundness.ListValue
import MojoGrimoireProofs.Soundness.LoadFirst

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
theorem PlainValue.unmade {e : Expr} (plain : PlainValue e) (y : Name) : e.unmade? y = none := by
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
  cases p <;> simp [Stmt.unmade?, plain.unmade]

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
      split
      · exact absurd rfl (kept _ _ _ _)
      · exact absurd rfl (kept _ _ _ _)
      · rfl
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
    (m : Machine) : ReadOnly (moved prog fuel ev w) m w := by
  unfold moved
  split
  · cases fuel <;> cases typed <;> exact ReadOnly.pure _ _
  · exact ReadOnly.pure _ _

/-- A value that the program writes reaches its destination as it is. -/
theorem PlainValue.moved {e : Expr} (plain : PlainValue e) (prog : Program) (fuel : Nat) (ev : Evaluators) (v : Value) :
    movedFrom prog fuel ev e v = pure v := by
  simp [movedFrom, plain.takes]

end MojoGrimoire.Soundness
