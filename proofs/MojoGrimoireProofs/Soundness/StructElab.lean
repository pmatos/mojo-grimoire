import MojoGrimoireProofs.Check.EnvCases
import MojoGrimoireProofs.Soundness.StructGrammar
import MojoGrimoireProofs.Soundness.ScalarElab
import MojoGrimoireProofs.Soundness.ListIndexElab

/-!
Elaboration leaves the expressions of the struct fragment as they are,
in a function that owns no slot to destroy. A read of a field of a struct
variable is a place of fields, with no index, so it has no temporary to
name and no value to destroy inside it. A construction, like a call of a
function of the fragment, returns a value, never a reference, and reads no
getter late.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Elab

/-- Naming temporaries keeps a place of fields. -/
theorem tempPlace_fields (prog : Program) (env : TyEnv) (acc : Temps) {x : Name} :
    ∀ {p : Place} {steps : List Interp.Step}, fieldSteps p = some (x, steps) → tempPlace prog env acc p = (p, acc)
  | .var _, _, _ => rfl
  | .field q f, _, path => by
    replace path := fieldSteps_field path
    obtain ⟨⟨y, inner⟩, hq, eq⟩ := path
    simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl, -⟩ := eq
    simp [tempPlace, tempPlace_fields prog env acc hq]
  | .index .., _, path | .transferred _, _, path => by simp [fieldSteps] at path

/-- Every call that the fragment admits returns a value, not a reference:
a call of a function, or a construction. -/
def NoOrigins (prog : Program) : Prop :=
  ∀ f sig, Check.OrdinaryCallee f →
      ((structFree prog f = true ∧ (Check.findCallee prog f = none → Check.unfitSig f = none)) ∨ constructs prog f = true) →
    Check.callSig prog f = .ok sig → sig.origin = none

/-- A construction of the fragment is no subscript read late. -/
theorem lateGetter_constructs {prog : Program} {f : Name} (h : constructs prog f = true) :
    Check.lateGetter prog f = false := by
  exact Check.lateGetter_of_none prog (calleeMethod_constructs h)

/-- A call of the fragment is no subscript read late. -/
theorem lateGetter_field {prog : Program} {f : Name} (h : structFree prog f = true ∨ constructs prog f = true) :
    Check.lateGetter prog f = false := by
  rcases h with h | h
  · exact lateGetter_free h
  · exact lateGetter_constructs h

/-- An argument of the fragment that is a call calls a function or
constructs a struct. -/
theorem opArg_call {prog : Program} {P : List (Name × Ty)} {f : Name} {args : List Expr}
    (h : opArg prog P (.call f args) = true) :
    (structFree prog f = true ∨ constructs prog f = true) ∧ opActuals prog P args (borrowParams prog f) = true ∧
      (P.lookup f).isNone = true := by
  simp only [opArg] at h
  split at h
  · rename_i cons
    simp only [Bool.and_eq_true] at h
    exact ⟨.inr cons, h.1.2, h.1.1⟩
  · simp only [opExpr, opFree, Bool.and_eq_true] at h
    exact ⟨.inl h.1.2.1, h.2, h.1.1⟩

/-- What a call of the fragment names: a function of the program, or a struct
that it constructs. -/
theorem opArg_named {prog : Program} {P : List (Name × Ty)} {f : Name} {args : List Expr}
    (h : opArg prog P (.call f args) = true) :
    (structFree prog f = true ∧ (Check.findCallee prog f = none → Check.unfitSig f = none)) ∨ constructs prog f = true :=
  (opArg_call h).1.imp_left fun free => ⟨free, opArg_fits h free⟩

/-- No argument of the fragment is read late. -/
theorem opArg_not_late {prog : Program} {P : List (Name × Ty)} {e : Expr} (h : opArg prog P e = true) :
    lateValue prog e = false ∧ isGetter prog e = false := by
  cases e with
  | call f args => simp [lateValue, isGetter, lateGetter_field (opArg_call h).1]
  | _ => first | exact ⟨rfl, rfl⟩ | simp [opArg, opExpr] at h

/-- A place of the fragment is a variable, a field of a struct parameter,
or an element of a list variable at an index of the fragment. -/
theorem opArg_place {prog : Program} {P : List (Name × Ty)} {p : Place}
    (h : opArg prog P (.place p) = true) :
    (∃ x steps, fieldSteps p = some (x, steps)) ∨
    (∃ x i, p = .index (.var x) i ∧ opExpr prog P i = true) := by
  cases p with
  | var x => exact .inl ⟨x, [], rfl⟩
  | field q f =>
    obtain ⟨x, -, -, steps, -, hs, -⟩ := fieldRead_parts (by simpa [opArg, opExpr] using h)
    exact .inl ⟨x, steps, hs⟩
  | index q i =>
    cases q with
    | var x =>
      simp only [opArg, opExpr, Bool.and_eq_true] at h
      exact .inr ⟨x, i, rfl, h.2⟩
    | _ => simp [opArg, opExpr, fieldRead] at h
  | transferred q => simp [opArg, opExpr, fieldRead] at h
  | deref x e => simp [opArg, opExpr, fieldRead] at h

/-- The forms of an argument of the fragment: a literal, a place, a call
of a function or a construction with arguments of the
fragment, or an operator on expressions of the fragment. -/
theorem opArg_cases {prog : Program} {P : List (Name × Ty)} {e : Expr} (h : opArg prog P e = true) :
    (∃ n, e = .int n) ∨ (∃ b, e = .bool b) ∨ (∃ p, e = .place p) ∨
    (∃ f args, e = .call f args ∧ (structFree prog f = true ∨ constructs prog f = true) ∧
      opActuals prog P args (borrowParams prog f) = true) ∨
    (∃ op a, e = .unary op a ∧ opExpr prog P a = true) ∨
    (∃ op a b, e = .binary op a b ∧ opExpr prog P a = true ∧ opExpr prog P b = true) := by
  cases e with
  | int n => exact .inl ⟨n, rfl⟩
  | bool b => exact .inr (.inl ⟨b, rfl⟩)
  | place p => exact .inr (.inr (.inl ⟨p, rfl⟩))
  | call f args =>
    obtain ⟨callee, hargs, -⟩ := opArg_call h
    exact .inr (.inr (.inr (.inl ⟨f, args, rfl, callee, hargs⟩)))
  | unary op a =>
    exact .inr (.inr (.inr (.inr (.inl ⟨op, a, rfl, by simp only [opArg, opExpr, Bool.and_eq_true] at h; exact h.2⟩))))
  | binary op a b =>
    simp only [opArg, opExpr, Bool.and_eq_true] at h
    exact .inr (.inr (.inr (.inr (.inr ⟨op, a, b, rfl, h.1, h.2⟩))))
  | _ => simp [opArg, opExpr] at h

/-- In a program of the fragment, every call it admits returns a value:
a function of the fragment has no origin, nor has a construction. -/
theorem OpFunctions.noOrigins {prog : Program} (fragment : OpFunctions prog) : NoOrigins prog := by
  intro f sig ordinary callee ok
  rcases callee with ⟨free, fits⟩ | cons
  · obtain ⟨fd, c, rfl⟩ := fragment.signature ordinary free fits ok
    rw [Check.funSig_origin, Check.resultOut_none c.noOut]
    exact c.origin
  · obtain ⟨_, _, ⟨_, _, sig⟩ | ⟨_, _, _, sig⟩⟩ := constructSig cons <;>
      rw [sig] at ok <;> cases ok <;> rfl

end MojoGrimoire.Soundness
