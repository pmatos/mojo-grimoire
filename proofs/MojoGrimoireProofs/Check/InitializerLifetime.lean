import MojoGrimoireProofs.Check.EndJoin
import MojoGrimoireProofs.Check.InitializerPaths
import MojoGrimoireProofs.Check.PartsLinkedAssign
import MojoGrimoireProofs.Check.PartsLinkedMove

/-!
The old receiver of an initializer must be safe to destroy when a return
replaces it. A write leaves a held part at or above the destination.
Any remaining uninitialized part would then witness a partly built
receiver, preventing that replacement.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The lifetime of the whole receiver may end. -/
def ReceiverMayEnd (prog : Program) (v : VarState) : Prop :=
  cannotEnd prog v.ty v.uninit v.moved v.held v.touched v.pieces 0 = false

/-- The record left by assigning a part of the receiver, as in
`PartsLinked.assignedRecord`. -/
def receiverAssigned (prog : Program) (v : VarState) (path : Path) : VarState :=
  let uninit := initPart prog v.uninit v.ty path
  let outside (us : List Path) := us.filter (!path.isPrefixOf ·)
  let pieces := union (outside v.pieces) ((above path v.uninit).flatMap (piecesTo · path))
  let whole := v.access == .constructing && v.name == "self" && !v.moved.contains [] && uninit.isEmpty
  { v with uninit, moved := outside v.moved, held := uninitialize v.held path,
           touched := union (outside v.touched) (above path v.held),
           pieces := if whole then pieces.filter (!·.isEmpty) else pieces }

/-- A receiver with nothing moved out has nothing moved out once a part of it is written. -/
theorem receiverAssigned_still {prog : Program} {v : VarState} {path : Path} (still : v.moved = []) :
    (receiverAssigned prog v path).moved = [] := by
  simp only [receiverAssigned, still, List.filter_nil]

/-- At each prefix of a declared path the next field belongs to the
type reached by the prefix. -/
theorem DeclaredPath.valid {prog : Program} {t : Ty} {q : Path}
    (path : DeclaredPath prog t q) : ValidPath prog t q := by
  intro c f pre
  obtain ⟨tail, rfl⟩ := pre
  rw [List.append_assoc] at path
  exact (DeclaredPath.drop c (f :: tail) path).1

/-- Writing a declared part of a receiver preserves the links between
its uninitialized parts, its held parts and its pieces. -/
theorem assigned_linked {prog : Program} {v : VarState} {q : Path}
    (ok : checkProgram prog = .ok ()) (named : ∀ sd ∈ prog.structs, sd.name.endsWith "}" = false)
    (linked : PartsLinked prog 0 v) (path : DeclaredPath prog v.ty q) : PartsLinked prog 0 (receiverAssigned prog v q) :=
  PartsLinked.assignedRecord (accepted_fields_distinct ok named) linked path.valid

/-- A write leaves something held. If any uninitialized part remained,
it and the held part would prevent the lifetime from ending. -/
theorem assigned_complete {prog : Program} {v : VarState} {q : Path}
    (linked : PartsLinked prog 0 v) (allowed : ReceiverMayEnd prog (receiverAssigned prog v q)) :
    (receiverAssigned prog v q).uninit = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro u mem
  change u ∈ initPart prog v.uninit v.ty q at mem
  have off : ¬ u <+: q := by
    rcases mem_initPart linked.apart mem with ⟨_, apart⟩ |
        ⟨_, _, _, _, c, f, r, g, rfl, _, _, ne, rfl⟩
    · exact apart.1
    · intro pre
      exact ne (List.cons_prefix_cons.mp ((List.prefix_append_right_inj c).mp pre)).1
  obtain ⟨h, held, up⟩ := prefix_uninitialize (us := v.held).mpr (Or.inr (List.prefix_refl q))
  have separate : ¬ u <+: h := fun pre => off (pre.trans up)
  apply Bool.eq_false_iff.mp allowed
  apply (cannotEnd_eq_true_iff ..).mpr
  refine Or.inr (Or.inr (Or.inr (Or.inr ((partlyBuilt_eq_true_iff ..).mpr (Or.inl ?_)))))
  exact ⟨u, mem, Nat.zero_le _, h, held, rfl,
    by simpa using (show u ≠ h from fun eq => separate (eq ▸ List.prefix_refl _)),
    Or.inl (by simpa using separate)⟩

/-- Viewing a list of disjoint parts from the root leaves it unchanged.
A list containing the root can contain no other part. -/
theorem partsWithin_root {hs : List Path} (apart : hs.Pairwise Apart) :
    partsWithin [] hs = hs := by
  unfold partsWithin
  split
  · rename_i found
    obtain ⟨h, mem, pre⟩ := List.any_eq_true.mp found
    have root := List.prefix_nil.mp (List.isPrefixOf_iff_prefix.mp pre)
    subst h
    cases hs with
    | nil => cases mem
    | cons x xs =>
      have head := (List.pairwise_cons.mp apart).1
      rcases List.mem_cons.mp mem with rfl | later
      · have empty := List.eq_nil_iff_forall_not_mem.mpr
          (show ∀ y, y ∉ xs from fun y my => (head y my).1 List.nil_prefix)
        rw [empty]
      · exact absurd List.nil_prefix (head [] later).2
  · rename_i missing
    unfold below
    rw [List.filter_eq_self.mpr ?_]
    · simp
    · intro h mem
      have ne : h ≠ [] := by
        rintro rfl
        exact missing (List.any_eq_true.mpr ⟨[], mem, rfl⟩)
      simp [List.isPrefixOf, ne]

/-- At a reachable replacement, the end rule for the root is the
lifetime rule for the receiver itself. -/
theorem receiverMayEnd_of_part {prog : Program} {v : VarState} {s last : State}
    (named : v.name = "self") (linked : PartsLinked prog 0 v) (live : s.live = true) (flow : s.phase = .flow)
    (ending : s.stage = .ends) (ok : (checkPartEnd prog v []).run s = .ok ((), last)) :
    ReceiverMayEnd prog v := by
  have allParts (hs : List Path) : atOrBelow [] hs = hs := by
    unfold atOrBelow
    induction hs <;> simp [List.isPrefixOf, *]
  apply Bool.eq_false_iff.mpr
  intro bad
  have whole : movesApart v.name = false := by rw [named]; decide +kernel
  simp [checkPartEnd, cannotEndPart, whole, allParts, partTy, partsWithin_root linked.apart,
    partsWithin_root linked.heldApart, bad, flowThrowAt, flowCheckAt, live, flow, ending] at ok
  cases ok

end MojoGrimoire.Check
