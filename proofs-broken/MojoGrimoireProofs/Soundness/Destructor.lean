import MojoGrimoireProofs.Check.EnvCases
import MojoGrimoireProofs.Soundness.DestroyPart
import MojoGrimoireProofs.Soundness.ScalarOperand
import MojoGrimoireProofs.Soundness.StructValue

/-!
Destroying complete values whose structs may have destructors. A
destructor runs from a cell of its own, which holds the value. The results
assume that every destructor is safe with less fuel than the destruction
has, as the proofs about calls assume of functions: its body changes
nothing outside that cell (`SafeDestructors`). Under that assumption,
destroying a value changes no part of the store, whatever its destructors
print and allocate. The results hold for any
relation between types and complete values whose parts are complete too
(`Wholes`), and the whole values of the struct fragment are such a relation
(`WholeValue.wholes`). The drops that start the body of a destructor destroy fields
of `self`, each complete, and leave the others as they were.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp MojoGrimoire.Elab

/-- Drops of distinct declared fields of `self` at the start of a block,
each conditional or not, from a cell of `self` that holds a complete value,
when every destructor is safe with less fuel: they clear those fields, and
the rest of the block runs with every other part as it was. -/
theorem destructorEntry {prog : Program} {W : Ty → Value → Prop} (rel : Wholes prog W) {s : Name}
    {sd : StructDecl} {loc : Nat} {v : Value} {m : Machine} {fields : List Name} {guarded : Place → Bool}
    {rest : List Stmt} {post : Env → Array Value → Prop} {ret : Result → Array Value → Prop} (fuel : Nat)
    (found : Check.Declares prog s sd) (slot : m.store[loc]? = some v) (whole : W (.struct s) v)
    (declared : ∀ f ∈ fields, ∃ u, Check.declaredTy sd f = some u) (distinct : fields.Nodup) (safe : SafeDestructors prog W fuel)
    (next : ∀ n ≤ fuel, ∀ t : Machine, Cleared (fields.map fun f => ⟨loc, [.field f]⟩) m.store t.store →
      Executes (execBlock prog n false (selfEnv s loc) rest) t post ret) :
    Executes (execBlock prog fuel false (selfEnv s loc)
      (fields.map (fun f => if guarded (.field (.var "self") f) then .dropIfPresent (.field (.var "self") f)
        else .drop (.field (.var "self") f)) ++ rest)) m post ret := by
  refine dropsThen fields fuel m (fun f mem => ?_) ?_ next
  · obtain ⟨u, typed⟩ := declared f mem
    obtain ⟨w, part, field⟩ := rel.field found whole typed
    refine ⟨.field (.var "self") f, guarded (.field (.var "self") f), ?_, fun n s' => selfField_located prog s loc f n s',
      fun n lt => ⟨fun _ mem => ⟨f, by simpa using mem⟩, w, by simp [partAt, slot, part],
        .inl (destroyComplete rel n (safe.mono (Nat.le_of_lt lt)) field)⟩⟩
    cases h : guarded (.field (.var "self") f) <;> simp [dropOf]
  · exact distinct.imp fun ne => .inr (by simp [Diverge, ne, Ne.symm ne])

end MojoGrimoire.Soundness
