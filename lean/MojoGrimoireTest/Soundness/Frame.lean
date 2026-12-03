import MojoGrimoire.Soundness.Frame

/-!
The live slot of a scalar alias and the two possible states of a scalar
initialized in only one branch.
-/

namespace MojoGrimoireTest.Soundness

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp MojoGrimoire.Soundness

private def program : Program := ⟨[], [], []⟩

private def aliasState : VarState :=
  ⟨"r", .int, .alias [.var "x"] false false false, [], [], [], [], []⟩

private def afterJoin : VarState := ⟨"x", .int, .owned, [[]], [], [[]], [], []⟩

-- A reference records no owned parts, even when its target holds an Int.
example : PartAgrees program aliasState [] (.int 7) := by
  exact ⟨.full (.int _), fun _ => .int _, by decide⟩

-- A scalar initialized in only one branch may be filled or empty.
example : PartAgrees program afterJoin [] (.int 7) := by
  exact ⟨.full (.int _), fun _ => .int _, by decide⟩

example : PartAgrees program afterJoin [] .uninit := by
  exact ⟨.blank _, by intro h; contradiction, by decide⟩

-- Replacing this partly built struct would get stuck in its destructor.
-- An Int slot cannot contain it, even after a join.
example : ¬ PartAgrees program afterJoin [] (.struct "S" [("a", .int 1), ("b", .uninit)]) := by
  intro h
  have shape := h.compatible
  change FitsSlot program .int _ at shape
  cases shape with
  | full typed => cases typed

private def start (vars : List VarState) : State :=
  { vars, live := true, stale := [], changes := [], phase := .flow }

private def owner (r : Ref) : Binding := ⟨r, true, .int, false⟩

-- Inspection below a blank can yield a blank even when a write to that
-- path would fail. An owned scalar is allocated at a root address.
example : ¬ FrameAgrees program (fun _ _ => True) (start [afterJoin])
    [("x", owner ⟨0, [.field "missing"]⟩)] ⟨#[.uninit], #[], 10⟩ := by
  intro frame
  obtain ⟨b, found, _, _, path, _⟩ := frame.owned afterJoin (by simp [start]) rfl
  change some (owner _) = some b at found
  cases found
  contradiction

-- Two owned names cannot be allocated at the same address.
example : ¬ FrameAgrees program (fun _ _ => True) (start [afterJoin, {afterJoin with name := "y"}])
    [("x", owner ⟨0, []⟩), ("y", owner ⟨0, []⟩)] ⟨#[.uninit], #[], 10⟩ := by
  intro frame
  have sep := frame.separate
  simp [owner] at sep

end MojoGrimoireTest.Soundness
