import MojoGrimoire.Check.State
import MojoGrimoireProofs.Soundness.StructValue

/-!
The layout of a receiver under construction and the pending paths that
cover its blank slots. Both the call contract and the proofs of field
updates use this description.
-/

namespace MojoGrimoire.Soundness

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

mutual
/-- The runtime value under construction has the declared type and shape
wherever it is initialized. Its nonempty struct nodes have materialized
field storage even when some or all of those fields are blank. -/
inductive InitializerValue (prog : Program) : Ty → Value → Prop where
  | uninit {t} (leaf : ∀ s, t ≠ .struct s) : InitializerValue prog t .uninit
  | emptyStruct {s sd} (found : findStruct prog s = some sd) (empty : sd.fields = []) :
      InitializerValue prog (.struct s) .uninit
  | scalar {t v} (h : ScalarValue t v) : InitializerValue prog t v
  | struct {s sd fs} (found : findStruct prog s = some sd) (fields : InitializerFields prog sd.fields fs) :
      InitializerValue prog (.struct s) (.struct s fs)

/-- The fields under construction follow the declared field list. -/
inductive InitializerFields (prog : Program) : List (Name × Ty) → List (Name × Value) → Prop where
  | nil : InitializerFields prog [] []
  | cons {x t v ds fs} (head : InitializerValue prog t v) (tail : InitializerFields prog ds fs) :
      InitializerFields prog ((x, t) :: ds) ((x, v) :: fs)
end

/-- Every blank slot at a declared field path is covered by one of the
checker's uninitialized markers, which can name the slot or an ancestor.
The runtime value under construction retains its typed field layout. -/
structure ReceiverPathReady (prog : Program) (t : Ty) (pending : List Path) (v : Value) : Prop where
  typed : InitializerValue prog t v
  covered : ∀ {q : Path} {u : Ty}, FieldPath prog t (q.map Step.field) u →
    v.get (q.map Step.field) = some .uninit → ∃ p ∈ pending, p <+: q

end MojoGrimoire.Soundness
