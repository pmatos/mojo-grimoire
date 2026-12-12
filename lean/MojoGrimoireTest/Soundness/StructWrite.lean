import MojoGrimoire.Check.Elaboration
import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run
import MojoGrimoire.Soundness.StructEffect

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

private def borrowed : Env := [("p", ⟨left, false, .struct "Pair", false⟩)]

/-- Only the part borrowed as a pair needs to be whole. The other
field in the cell can remain blank across both mutations. -/
example (ok : checkProgram pairs = .ok ()) {m : Machine} (slot : m.store[0]? = some container) :
    Executes (do writeRef first (.int 5); writeRef second (.int 12)) m (fun _ store =>
      partAt store first = some (.int 5) ∧ partAt store second = some (.int 12) ∧
      partAt store right = some .uninit ∧ OverwritesAt [first, second] borrowed m.store store ∧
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
  have oneChange : OverwritesAt [first, second] borrowed m.store mid :=
    one.overwrites root held originalWhole ⟨_, .head _, rfl⟩ (.head _)
  have twoChange : OverwritesAt [first, second] borrowed mid store :=
    two.overwrites one.root next typed ⟨_, .head _, rfl⟩ (.tail _ (.head _))
  intro depth
  rw [runReadBind]
  erw [one.run m.output depth]
  dsimp only
  erw [two.run m.output depth]
  obtain ⟨_, value, _, _, part, full⟩ := two.updated
  exact ⟨rfl, stays, two.written, other, oneChange.trans twoChange, value, part, full⟩

private def outer : Env := [("o", ⟨⟨0, []⟩, false, .struct "Outer", false⟩)]

/-- Return from a callee that borrowed just the left pair. A delayed
operand and a second borrow both survive. A write confined to the other
pair, or a call with no mutable struct paths, cannot explain the result. -/
example (ok : checkProgram pairs = .ok ()) {store : Array Value}
    (slot : store[0]? = some container) :
    ∃ after, OverwritesAt [left] outer store after ∧
      OperandAt after .int (.loc first) ∧
      ArgAt pairs outer after ⟨.read, "q", .struct "Pair"⟩ (.place left) ∧
      partAt after first = some (.int 7) ∧ partAt after right = some .uninit ∧
      ¬ OverwritesAt [right] outer store after ∧ ¬ Overwrites outer store after := by
  have root : StructRoot store left := ⟨_, _, slot⟩
  have held : partAt store left = some original := by rw [partAt, show left.loc = 0 from rfl, slot]; rfl
  obtain ⟨after, write⟩ := originalWhole.writeField ok root held firstField (.scalar (.int 7))
  have effect : OverwritesAt [first] borrowed store after :=
    write.overwrites root held originalWhole ⟨_, .head _, rfl⟩ (.head _)
  have body := Confined.ofOverwrites effect
  have complete : Borrowed pairs borrowed after := by
    intro b mem _ _
    obtain rfl := List.mem_singleton.mp mem
    obtain ⟨_, _, _, _, now, full⟩ := write.updated
    exact ⟨_, now, .inl full⟩
  have prior : OverwritesAt [first] outer store store := (Overwrites.refl outer store).within (by simp)
  have call := body.overwrites_bound complete prior (by
    intro b mem
    obtain rfl := List.mem_singleton.mp mem
    exact .inr (.inr root)) (by simp [borrowed]) (by
      intro r mem
      obtain rfl := List.mem_singleton.mp mem
      exact ⟨_, .head _, rfl⟩)
  have change : OverwritesAt [left] outer store after := call.within (by
    intro r mem
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨_, .head _, rfl, ⟨[.field "a"], rfl⟩⟩)
  have operand : OperandAt store .int (.loc first) := .loc slot rfl (.int 4)
  have arg : ArgAt pairs outer store ⟨.read, "q", .struct "Pair"⟩ (.place left) :=
    .inr (.inl ⟨rfl, ⟨_, rfl⟩, ⟨_, .head _, rfl⟩, root, _, held, originalWhole⟩)
  have unchanged := (change.structChange slot).kept right.path (by
    simp [left, right, Overlaps, List.cons_prefix_cons])
  refine ⟨after, change, operand.overwrite change, ArgAt.overwrite arg change (.inr ok),
    write.written, ?_, ?_, ?_⟩
  · rw [slot] at unchanged
    exact unchanged
  · intro wrong
    have same := (wrong.structChange slot).kept first.path (by
      simp [first, right, Overlaps, List.cons_prefix_cons])
    rw [slot] at same
    have contradiction : some (Value.int 7) = some (.int 4) := write.written.symm.trans same
    cases contradiction
  · intro wrong
    have same := (wrong.structChange slot).unchanged (by simp)
    have value : partAt after first = some (.int 4) := by
      rw [partAt, show first.loc = 0 from rfl, same, slot]
      rfl
    cases value.symm.trans write.written

/-- Replacing an entire pair preserves both a previously located field
and the whole outer value. -/
example (ok : checkProgram pairs = .ok ()) {store : Array Value}
    (slot : store[0]? = some (.struct "Outer" [("left", original), ("right", original)])) :
    ∃ after, OverwritesAt [left] outer store after ∧
      OperandAt after .int (.loc second) ∧
      ∃ v, after[0]? = some v ∧ WholeValue pairs (.struct "Outer") v := by
  let root : Ref := ⟨0, []⟩
  have held : partAt store root = some (.struct "Outer" [("left", original), ("right", original)]) := by
    rw [partAt_root, slot]
  have whole : WholeValue pairs (.struct "Outer") (.struct "Outer" [("left", original), ("right", original)]) :=
    .struct rfl (.cons originalWhole (.cons originalWhole .nil))
  have path : FieldPath pairs (.struct "Outer") (["left"].map Step.field) (.struct "Pair") :=
    .field rfl rfl .nil
  have pair : WholeValue pairs (.struct "Pair") (.struct "Pair" [("a", .int 9), ("b", .int 8)]) :=
    .struct rfl (.cons (.scalar (.int 9)) (.cons (.scalar (.int 8)) .nil))
  obtain ⟨after, write⟩ := whole.writeField ok ⟨_, _, slot⟩ held path pair
  have effect : OverwritesAt [left] outer store after :=
    write.overwrites ⟨_, _, slot⟩ held whole ⟨_, .head _, rfl⟩ (.head _)
  have operand : OperandAt store .int (.loc second) := .loc slot rfl (.int 2)
  exact ⟨after, effect, operand.overwrite effect, by
    simpa only [root, partAt_root] using effect.whole held whole (fun _ _ => .inr ok)⟩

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
