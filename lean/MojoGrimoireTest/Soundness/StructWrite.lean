import MojoGrimoire.Check.Elaboration
import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run
import MojoGrimoire.Soundness.StructWrite

/-!
Two writes through a borrow of a nested pair, and source examples of
sibling arguments, a repeated argument and a temporary passed mutably.
-/

namespace MojoGrimoireTest.Soundness.StructWrite

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp MojoGrimoire.Parse MojoGrimoire.Soundness

private def pairs : Program :=
  ⟨[⟨"Pair", [("a", .int), ("b", .int)], .none, true, none, none, [], [], false, []⟩,
    ⟨"Outer", [("left", .struct "Pair"), ("right", .struct "Pair")], .none, true, none, none, [], [], false, []⟩],
    [⟨"main", [], .noneType, [], none, false⟩], []⟩

private def original : Value :=
  .struct "Pair" [("a", .int 4), ("b", .int 2)]

private theorem originalWhole : WholeValue pairs (.struct "Pair") original :=
  .struct rfl (.cons (.scalar (.int 4)) (.cons (.scalar (.int 2)) .nil))

private theorem firstField : FieldPath pairs (.struct "Pair") (["a"].map Step.field) .int :=
  .field rfl rfl .nil

private def container : Value :=
  .struct "Outer" [("left", original), ("right", .uninit)]

private def left : Ref := ⟨0, [.field "left"]⟩
private def first : Ref := ⟨0, [.field "left", .field "a"]⟩
private def second : Ref := ⟨0, [.field "left", .field "b"]⟩
private def right : Ref := ⟨0, [.field "right"]⟩

#guard (checkProgram pairs).toOption.isSome

/-- Only the part borrowed as a pair needs to be whole. The other
field in the cell can remain blank across both mutations. -/
example (ok : checkProgram pairs = .ok ()) {m : Machine} (slot : m.store[0]? = some container) :
    Executes (do writeRef first (.int 5); writeRef second (.int 12)) m (fun _ store =>
      partAt store first = some (.int 5) ∧ partAt store second = some (.int 12) ∧
      partAt store right = some .uninit ∧
      ∃ next, partAt store left = some next ∧ WholeValue pairs (.struct "Pair") next) := by
  have root : StructRoot m.store left := ⟨_, _, slot⟩
  have held : partAt m.store left = some original := by rw [partAt, show left.loc = 0 from rfl, slot]; rfl
  have blank : partAt m.store right = some .uninit := by rw [partAt, show right.loc = 0 from rfl, slot]; rfl
  have b : FieldPath pairs (.struct "Pair") (["b"].map Step.field) .int := .field rfl rfl .nil
  obtain ⟨mid, one⟩ := originalWhole.writeField ok root held firstField (.scalar (.int 5))
  obtain ⟨_, _, _, _, next, typed⟩ := one.updated
  obtain ⟨store, two⟩ := typed.writeField ok one.root next b (.scalar (.int 12))
  have stays := two.spares.parts first _ one.written (by
    simp [RefApart, first, left, Diverge, List.cons_prefix_cons])
  have other := (one.spares.trans two.spares).parts right _ blank (by
    simp [RefApart, right, left, Diverge, List.cons_prefix_cons])
  intro depth
  rw [runReadBind]
  erw [one.run m.output depth]
  dsimp only
  erw [two.run m.output depth]
  obtain ⟨_, value, _, _, part, full⟩ := two.updated
  exact ⟨rfl, stays, two.written, other, value, part, full⟩

/-- A caller forwarding a field can account for a change to that field
as a change at the longer path in its own struct. -/
example (ok : checkProgram pairs = .ok ()) {store : Array Value}
    (slot : store[0]? = some (.struct "Outer" [("left", original), ("right", original)])) :
    ∃ after, FieldWrite pairs "Outer" ⟨0, []⟩ ["left", "a"] (.int 7) store after := by
  have part : partAt store left = some original := by rw [partAt, show left.loc = 0 from rfl, slot]; rfl
  obtain ⟨after, effect⟩ := originalWhole.writeField ok ⟨_, _, slot⟩ part firstField (.scalar (.int 7))
  have held : partAt store ⟨0, []⟩ = some (.struct "Outer" [("left", original), ("right", original)]) := by
    rw [partAt_root, slot]
  have path : FieldPath pairs (.struct "Outer") (["left"].map Step.field) (.struct "Pair") :=
    .field rfl rfl .nil
  exact ⟨after, effect.enclosing ok ⟨_, _, slot⟩ held
    (.struct rfl (.cons originalWhole (.cons originalWhole .nil))) path⟩

private def borrowed : Env := [("p", ⟨left, false, .struct "Pair", false⟩)]

/-- Assignment through the parameter follows the borrow before the field
step, narrows the literal and leaves the sibling in place. -/
example (ok : checkProgram pairs = .ok ()) {m : Machine} (slot : m.store[0]? = some container) (fuel : Nat) :
    Executes (execStmt pairs fuel false borrowed (.assign (.field (.var "p") "a") (.int 7))) m
      (fun env store => env = borrowed ∧ partAt store first = some (.int 7) ∧
        partAt store second = some (.int 2)) := by
  have noDeinit : NoDeinit pairs := by simp [NoDeinit, pairs]
  apply (assignStructField (base := left) (x := "p") (Q := fun w store => w = .intLit 7 ∧ store = m.store)
    ok noDeinit rfl rfl firstField _ false).weaken
  · rintro _ _ ⟨rfl, _, _, ⟨rfl, rfl⟩, effect⟩
    have old : partAt m.store second = some (.int 2) := by rw [partAt, show second.loc = 0 from rfl, slot]; rfl
    exact ⟨rfl, effect.written, effect.spares.parts second _ old (by
      simp [RefApart, second, left, Diverge, List.cons_prefix_cons])⟩
  · intro n _
    have read : ReadOnly (evalExpr pairs n borrowed (.int 7)) m (.intLit 7) :=
      fun depth => readInt pairs n borrowed 7 {m with depth}
    apply read.executes.weaken
    rintro _ _ ⟨rfl, rfl⟩
    exact ⟨⟨rfl, rfl⟩, .scalar (.intLit 7), ⟨_, _, slot⟩, original,
      by rw [partAt, show left.loc = 0 from rfl, slot]; rfl,
      originalWhole⟩

private def siblings : String :=
  "@fieldwise_init\nstruct Pair(Movable):\n    var a: Int\n    var b: Int\n\n" ++
  "@fieldwise_init\nstruct Outer(Movable):\n    var left: Pair\n    var right: Pair\n\n" ++
  "def bump(mut a: Int, mut b: Int):\n    a += 1\n    b += 10\n\n" ++
  "def change(mut p: Outer):\n" ++
  "    p.left.a = p.right.b\n" ++
  "    bump(p.left.a, p.left.b)\n" ++
  "    bump(p.left.a, p.right.a)\n\n" ++
  "def main():\n" ++
  "    var p = Outer(Pair(1, 2), Pair(3, 4))\n" ++
  "    change(p)\n" ++
  "    print(p.left.a, p.left.b, p.right.a, p.right.b)\n"

private def outcome (text : String) : Option Outcome := do
  let source ← (parse text).toOption.bind SourceProgram.ofCore?
  match checkSource source with
  | .error r => return .rejected r
  | .ok ir => return runMain ir.core 1000

private def forwarded : String :=
  (siblings.replace "def change" "def assign(mut q: Pair):\n    q.a = q.b\n    q.b = 10\n\ndef change").replace
    "p.left.a = p.right.b" "assign(p.left)"

#guard outcome siblings == some (.finished ["6 12 13 4"])
#guard outcome forwarded == some (.finished ["4 20 13 4"])

private def rejection (text : String) : Option CheckError := do
  let .rejected r ← outcome text | none
  return r.error

#guard rejection (siblings.replace "p.left.b)" "p.left.a)") ==
  some (.argumentExclusivity (.field (.field (.var "p") "left") "a"))
#guard rejection (siblings.replace "change(p)" "change(Outer(Pair(1, 2), Pair(3, 4)))") ==
  some (.immutablePlace (.var "change"))

end MojoGrimoireTest.Soundness.StructWrite
