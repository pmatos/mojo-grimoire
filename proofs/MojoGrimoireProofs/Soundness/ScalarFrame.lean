import MojoGrimoireProofs.Soundness.FrameCell

/-!
Scalar frames relate the checker's list of variables to the
interpreter's environment by name. Each variable that is no reference has
an allocated cell. A local or a parameter passed by value is bound at
the root. A borrow can name a whole part of a struct cell, including
a mutable scalar field when `parts` is enabled. During construction,
the receiver occupies its own cell with whole values at initialized
paths. The checker
lists a function's parameters in the reverse of the order in which the
interpreter binds them, so the relation is by name, not by position.
Two such variables overlap only when both are `read` parameters, which the
function never changes, so an update of a variable that may change
changes no other one, including one that happens to hold a blank.

A reference bound with `ref` has no cell of its own. The frame records
that its binding is not owned and writes through, that it lies at one of
its origins unless it may point into a temporary (`RefFrame`), and that its origins start from variables
declared before it (`PositionalRooted`), whether or not they hold a value
yet. It records no value for it: a read through it recovers the
initialization of its origins from the checker (`checkedAliasVar`).
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp MojoGrimoire.Check.TypeCleanup

/-- The extra binding in an initializer expression is a receiver in
its own cell. Every initialized field has a whole value, even when the
whole receiver cannot yet be read. Ordinary frames instead have
references, for which the binding records no value. -/
abbrev ExtraBinding (building : Bool) (prog : Program) (store : Array Value)
    (v : VarState) (b : Binding) : Prop :=
  match building with
  | false => RefBinding v b
  | true => v.access = .constructing ∧ b.alias = false ∧ b.ref.path = [] ∧
      ∃ w, store[b.ref.loc]? = some w ∧ (∀ t, ¬ ScalarValue t w) ∧
        ∀ {q : Path} {u : Ty}, FieldPath prog v.ty (q.map Step.field) u →
          initialized v.uninit q = true → ∃ part, w.get (q.map Step.field) = some part ∧ WholeValue prog u part

/-- Which borrowed parts and field writes are available to expressions.
The hypotheses for calls at a fuel also hold at smaller fuels, and
validate the declarations used to preserve whole struct values. -/
structure EvalContext (prog : Program) where
  parts : Bool
  fields : List Ref
  ready : Nat → Prop
  mono : ∀ {n k}, ready n → k ≤ n → ready k
  accepted : ∀ {n}, ready n → checkProgram prog = .ok ()

end MojoGrimoire.Soundness
