import MojoGrimoire.Check.Instantiate
import MojoGrimoireProofs.Soundness.InitializerGrammar
import MojoGrimoireProofs.Soundness.ReceiverShape
import MojoGrimoireProofs.Soundness.ListValue

/-!
What running code does to the cells it does not own. A function body
starts with its parameters, each bound to a part of a cell, so it may
change only those cells and the ones it allocates. The current call
grammar permits no writes to paths in struct cells. The frame of a body
lets two parameters overlap only when both are `read` parameters,
which the body never changes. A
statement changes only the cells of its own variables and the ones it
allocates. A body can rely on ordinary functions and eligible initializers
being safe to call with less fuel. An explicit initializer additionally
receives a blank receiver in a separate cell and must complete it on
every successful exit.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- The result `r` is a value of the type `t`: `None` for the type `None`,
or a scalar of a scalar type. -/
def Returns (t : Ty) (r : Result) : Prop :=
  ∃ v, r = .value v ∧ ValueOf t v

/-- A returned value stays one of its result type when its integer literals
narrow. -/
theorem Returns.narrow {t : Ty} {r : Result} (h : Returns t r) : Returns t r.narrow := by
  obtain ⟨v, rfl, hv⟩ := h
  exact ⟨v.narrow, rfl, hv.narrow⟩

/-- The cells of two of the variables `env` that bind the parameters
`params`, of different names, overlap only when both parameters are `read`
parameters. -/
def ParamsApart (params : List Param) (env : Env) : Prop :=
  ∀ prm b, (prm, b) ∈ params.zip env → ∀ prm' b', (prm', b') ∈ params.zip env → b.1 ≠ b'.1 →
    Overlaps b.2.ref b'.2.ref → prm.conv = .read ∧ prm'.conv = .read

/-- A new parameter that overlaps another only when both are `read` keeps
the parameters apart. -/
theorem ParamsApart.consRead {params : List Param} {env : Env} (apart : ParamsApart params env)
    (prm : Param) {b : Name × Binding}
    (away : ∀ q c, (q, c) ∈ params.zip env → Overlaps b.2.ref c.2.ref → prm.conv = .read ∧ q.conv = .read) :
    ParamsApart (prm :: params) (b :: env) := by
  intro q c hc q' c' hc' ne over
  simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hc hc'
  rcases hc with ⟨rfl, rfl⟩ | hc <;> rcases hc' with ⟨rfl, rfl⟩ | hc'
  · exact absurd rfl ne
  · exact away q' c' hc' over
  · exact (away q c hc ⟨over.1.symm, over.2.symm⟩).symm
  · exact apart q c hc q' c' hc' ne over

/-- The kinds of parameter that can borrow from a struct cell. A
read-only borrow names a struct. With mutable field arguments enabled
the borrow may instead name any whole part, including a scalar. -/
def StructBorrow (parts : Bool) (prm : Param) : Prop :=
  (prm.conv = .read ∧ ∃ S, prm.ty = .struct S) ∨ parts = true ∧ prm.conv = .mutable

end MojoGrimoire.Soundness
