import MojoGrimoire.Check.Program
import MojoGrimoire.Soundness.ReceiverPath

/-!
The receiver of an initializer at a nested field path. `Outer` has a
field `inner` of the struct `Pair`, which has two `Int` fields. Writing
`self.inner.first` into the blank receiver writes that part, leaves
`self.inner.second` blank, and leaves exactly `inner.second`
uninitialized.
-/

namespace MojoGrimoireTest.Soundness.ReceiverPath

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp MojoGrimoire.Soundness

private def nestedPair : StructDecl :=
  ⟨"Pair", [("first", .int), ("second", .int)], .none, true, none, none, [], [], false, []⟩

private def nestedOuter : StructDecl :=
  ⟨"Outer", [("inner", .struct "Pair")], .none, true, none, none, [], [], false, []⟩

private def nestedProgram : Program :=
  ⟨[nestedPair, nestedOuter], [⟨"main", [], .noneType, [], none, false⟩], []⟩

private def nestedBlank : Value :=
  .struct "Outer" [("inner", .struct "Pair" [("first", .uninit), ("second", .uninit)])]

#guard (match checkProgram nestedProgram with | .ok _ => true | .error _ => false)

#guard initPart nestedProgram [[]] (.struct "Outer") ["inner", "first"] == [["inner", "second"]]
#guard initPart nestedProgram [["inner", "second"]] (.struct "Outer") ["inner", "second"] == []
#guard initPart nestedProgram [["inner", "second"]] (.struct "Outer") [] == []

/-- The first actual nested write exposes the written field and leaves its
sibling blank, with exactly that sibling still pending. -/
example (ok : checkProgram nestedProgram = .ok ()) {m : Machine} (slot : m.store[0]? = some nestedBlank) :
    Executes (writeRef ⟨0, [.field "inner", .field "first"]⟩ (.int 3)) m (fun _ store =>
      partAt store ⟨0, [.field "inner", .field "first"]⟩ = some (.int 3) ∧
      partAt store ⟨0, [.field "inner", .field "second"]⟩ = some .uninit ∧
      ∃ next, store[0]? = some next ∧ ReceiverPathReady nestedProgram (.struct "Outer") [["inner", "second"]] next) := by
  have scalar : InitializerValue nestedProgram .int .uninit := .uninit (by intro s h; cases h)
  have before : ReceiverPathReady nestedProgram (.struct "Outer") [[]] nestedBlank :=
    .blank (.struct rfl (.cons (.struct rfl (.cons scalar (.cons scalar .nil))) .nil))
  have written : FieldPath nestedProgram (.struct "Outer") (["inner", "first"].map Step.field) .int :=
    .field rfl rfl (.field rfl rfl .nil)
  apply (before.write ok slot written (.scalar (.int 3))).weaken
  rintro _ _ ⟨read, ⟨next, nextSlot, ready⟩, spares⟩
  have old : partAt m.store ⟨0, [.field "inner", .field "second"]⟩ = some .uninit := by
    simpa only [partAt, slot, Option.bind_some] using
      (show nestedBlank.get [.field "inner", .field "second"] = some .uninit from rfl)
  have stays := spares.parts _ _ old (fun r mem => by
    simp only [List.mem_singleton] at mem
    subst r
    right
    simp [Diverge, List.cons_prefix_cons])
  exact ⟨read, stays, next, nextSlot, ready⟩

end MojoGrimoireTest.Soundness.ReceiverPath
