import MojoGrimoire.Check.Exit

/-!
Facts about `holdsAll`, the test of whether parts that may hold a value
hold all of a part. Its fuel is the depth of the deepest part in the list,
which changes when a join folds parts into an ancestor; these facts free
it from the fuel. A list that holds a part also holds each part below it
along fields of their types, holds a part whose fields it holds, keeps
holding it when each of its parts is replaced by one at or above it, and
does not need its parts that are apart from the part.

They serve the invariant of `MojoGrimoire.Check.PartsLinked`.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- A path whose every step is a field of the type of the part above it,
in a value of type `t`. -/
def ValidPath (prog : Program) (t : Ty) (p : Path) : Prop :=
  ∀ c f, c ++ [f] <+: p → f ∈ fieldNames prog (partTy prog t c)

/-- No path names a part of an unknown type. -/
theorem partTy_unknown (prog : Program) : ∀ p : Path, partTy prog .unknown p = .unknown
  | [] => rfl
  | _ :: _ => rfl

/-- The type of a part below a part is the type of the path from it. -/
theorem partTy_append (prog : Program) (t : Ty) (a b : Path) :
    partTy prog t (a ++ b) = partTy prog (partTy prog t a) b := by
  induction a generalizing t with
  | nil => rfl
  | cons f rest ih =>
    simp only [List.cons_append, partTy]
    split
    · exact ih _
    · exact (partTy_unknown prog b).symm

/-- A prefix of a valid path is valid. -/
theorem ValidPath.prefix {prog : Program} {t : Ty} {p q : Path} (valid : ValidPath prog t q)
    (pre : p <+: q) : ValidPath prog t p :=
  fun c f step => valid c f (step.trans pre)

/-- A valid path extended by a field of its part's type is valid. -/
theorem ValidPath.field {prog : Program} {t : Ty} {p : Path} {f : Name} (valid : ValidPath prog t p)
    (mem : f ∈ fieldNames prog (partTy prog t p)) : ValidPath prog t (p ++ [f]) := by
  intro c g step
  rcases List.prefix_concat_iff.mp step with same | shorter
  · obtain ⟨rfl, single⟩ := List.append_inj' same rfl
    injection single with eq
    exact eq ▸ mem
  · exact valid c g shorter

/-- The largest length among the parts `hs`, the fuel of `holdsAll`. -/
theorem length_le_depth {hs : List Path} {h : Path} (mem : h ∈ hs) :
    h.length ≤ hs.foldl (fun n h => max n h.length) 0 := by
  suffices ∀ k, h ∈ hs ∨ h.length ≤ k → h.length ≤ hs.foldl (fun n h => max n h.length) k from
    this 0 (Or.inl mem)
  clear mem
  induction hs with
  | nil => intro k h; simp_all
  | cons x rest ih =>
    intro k hk
    simp only [List.foldl_cons]
    apply ih
    rcases hk with hk | hk
    · rcases List.mem_cons.mp hk with rfl | hk
      · exact Or.inr (Nat.le_max_right _ _)
      · exact Or.inl hk
    · exact Or.inr (Nat.le_trans hk (Nat.le_max_left _ _))

/-- More fuel never stops `holdsAll` from holding a part. -/
theorem holdsAll.go_mono {prog : Program} {t : Ty} {hs : List Path} {n m : Nat} {q : Path}
    (held : holdsAll.go prog t hs n q = true) (le : n ≤ m) : holdsAll.go prog t hs m q = true := by
  induction n generalizing m q with
  | zero =>
    cases m <;> simp_all [holdsAll.go]
  | succ n ih =>
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    simp only [holdsAll.go, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true] at held ⊢
    rcases held with pre | ⟨fs, all⟩
    · exact Or.inl pre
    · exact Or.inr ⟨fs, fun f mem => ih (all f mem) (by omega)⟩

/-- A part that `holdsAll` holds at any fuel has a part of the list at or
above it, or one deeper than it. -/
theorem holdsAll.go_meets {prog : Program} {t : Ty} {hs : List Path} {n : Nat} {q : Path}
    (held : holdsAll.go prog t hs n q = true) :
    (∃ h ∈ hs, h <+: q) ∨ ∃ h ∈ hs, q.length < h.length := by
  induction n generalizing q with
  | zero =>
    simp only [holdsAll.go, List.any_eq_true, List.isPrefixOf_iff_prefix] at held
    exact Or.inl held
  | succ n ih =>
    simp only [holdsAll.go, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
      List.isPrefixOf_iff_prefix, Bool.not_eq_true', List.isEmpty_eq_false_iff] at held
    rcases held with pre | ⟨fs, all⟩
    · exact Or.inl pre
    · obtain ⟨f, mem⟩ := List.exists_mem_of_ne_nil _ fs
      rcases ih (all f mem) with ⟨h, hm, pre⟩ | ⟨h, hm, deep⟩
      · rcases List.prefix_concat_iff.mp pre with rfl | shorter
        · exact Or.inr ⟨_, hm, by simp⟩
        · exact Or.inl ⟨h, hm, shorter⟩
      · exact Or.inr ⟨h, hm, by simp at deep; omega⟩

/-- Fuel as deep as the list's deepest part, counted from the part, is
enough. -/
theorem holdsAll.go_enough {prog : Program} {t : Ty} {hs : List Path} {n m : Nat} {q : Path}
    (held : holdsAll.go prog t hs n q = true)
    (enough : hs.foldl (fun n h => max n h.length) 0 ≤ m + q.length) :
    holdsAll.go prog t hs m q = true := by
  induction n generalizing m q with
  | zero => exact holdsAll.go_mono held (Nat.zero_le _)
  | succ n ih =>
    have unfolded := held
    simp only [holdsAll.go, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true] at unfolded
    rcases unfolded with pre | ⟨fs, all⟩
    · cases m <;> simp_all [holdsAll.go]
    · cases m with
      | succ m =>
        simp only [holdsAll.go, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true]
        exact Or.inr ⟨fs, fun f mem => ih (all f mem) (by simp; omega)⟩
      | zero =>
        simp only [holdsAll.go]
        simp only [Bool.not_eq_true', List.isEmpty_eq_false_iff] at fs
        obtain ⟨f, mem⟩ := List.exists_mem_of_ne_nil _ fs
        rcases holdsAll.go_meets (all f mem) with ⟨h, hm, pre⟩ | ⟨h, hm, deep⟩
        · rcases List.prefix_concat_iff.mp pre with rfl | shorter
          · have := length_le_depth hm; simp at this; omega
          · exact List.any_eq_true.mpr ⟨h, hm, List.isPrefixOf_iff_prefix.mpr shorter⟩
        · have := length_le_depth hm; simp at deep; omega

/-- `holdsAll` holds a part exactly when its recursion does at some fuel. -/
theorem holdsAll_iff (prog : Program) (t : Ty) (hs : List Path) (q : Path) :
    holdsAll prog t hs q = true ↔ ∃ n, holdsAll.go prog t hs n q = true :=
  ⟨fun held => ⟨_, held⟩, fun ⟨_, held⟩ => holdsAll.go_enough held (Nat.le_add_right _ _)⟩

/-- A list holds all of a part with one of its parts at or above it. -/
theorem holdsAll_of_prefix {prog : Program} {t : Ty} {hs : List Path} {h q : Path}
    (mem : h ∈ hs) (pre : h <+: q) : holdsAll prog t hs q = true :=
  (holdsAll_iff ..).mpr ⟨0, List.any_eq_true.mpr ⟨h, mem, List.isPrefixOf_iff_prefix.mpr pre⟩⟩

/-- A list holds all of a struct part whose fields it each holds all of. -/
theorem holdsAll_of_fields {prog : Program} {t : Ty} {hs : List Path} {q : Path}
    (some : fieldNames prog (partTy prog t q) ≠ [])
    (each : ∀ f ∈ fieldNames prog (partTy prog t q), holdsAll prog t hs (q ++ [f]) = true) :
    holdsAll prog t hs q = true := by
  refine (holdsAll_iff ..).mpr ⟨hs.foldl (fun n h => max n h.length) 0 + 1, ?_⟩
  simp only [holdsAll.go, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
    List.isEmpty_eq_false_iff]
  exact Or.inr ⟨some, each⟩

/-- A list that holds all of a part holds each of its fields. -/
theorem holdsAll_field {prog : Program} {t : Ty} {hs : List Path} {q : Path} {f : Name}
    (held : holdsAll prog t hs q = true) (mem : f ∈ fieldNames prog (partTy prog t q)) :
    holdsAll prog t hs (q ++ [f]) = true := by
  obtain ⟨n, go⟩ := (holdsAll_iff ..).mp held
  cases n with
  | zero =>
    obtain ⟨h, hm, pre⟩ := List.any_eq_true.mp go
    exact holdsAll_of_prefix hm ((List.isPrefixOf_iff_prefix.mp pre).trans (List.prefix_append _ _))
  | succ n =>
    simp only [holdsAll.go, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true] at go
    rcases go with pre | ⟨_, all⟩
    · obtain ⟨h, hm, pre⟩ := List.any_eq_true.mp pre
      exact holdsAll_of_prefix hm ((List.isPrefixOf_iff_prefix.mp pre).trans (List.prefix_append _ _))
    · exact (holdsAll_iff ..).mpr ⟨n, all f mem⟩

/-- A list that holds all of a part holds each part below it along fields. -/
theorem holdsAll_below {prog : Program} {t : Ty} {hs : List Path} {p q : Path}
    (held : holdsAll prog t hs p = true) (pre : p <+: q) (valid : ValidPath prog t q) :
    holdsAll prog t hs q = true := by
  obtain ⟨r, rfl⟩ := pre
  induction r generalizing p with
  | nil => simpa using held
  | cons f r ih =>
    have step : p ++ f :: r = p ++ [f] ++ r := by simp
    rw [step] at valid ⊢
    exact ih (holdsAll_field held (valid p f (by simp))) valid

/-- Replacing the list by one that holds all of each valid part of it keeps
a valid part held. -/
theorem holdsAll_trans {prog : Program} {t : Ty} {hs hs' : List Path} {q : Path}
    (held : holdsAll prog t hs q = true) (valid : ValidPath prog t q)
    (each : ∀ h ∈ hs, ValidPath prog t h → holdsAll prog t hs' h = true) :
    holdsAll prog t hs' q = true := by
  obtain ⟨n, go⟩ := (holdsAll_iff ..).mp held
  clear held
  induction n generalizing q with
  | zero =>
    obtain ⟨h, hm, pre⟩ := List.any_eq_true.mp go
    have pre := List.isPrefixOf_iff_prefix.mp pre
    exact holdsAll_below (each h hm (valid.prefix pre)) pre valid
  | succ n ih =>
    simp only [holdsAll.go, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true] at go
    rcases go with pre | ⟨fs, all⟩
    · obtain ⟨h, hm, pre⟩ := List.any_eq_true.mp pre
      have pre := List.isPrefixOf_iff_prefix.mp pre
      exact holdsAll_below (each h hm (valid.prefix pre)) pre valid
    · simp only [Bool.not_eq_true', List.isEmpty_eq_false_iff] at fs
      exact holdsAll_of_fields fs fun f mem => ih (valid.field mem) (all f mem)

/-- A list holds all of a part when its parts at, above or below the part
are each at or below a part of another list that does. -/
theorem holdsAll_mono {prog : Program} {t : Ty} {hs hs' : List Path} {q : Path}
    (held : holdsAll prog t hs q = true)
    (cover : ∀ h ∈ hs, (h <+: q ∨ q <+: h) → ∃ h' ∈ hs', h' <+: h) :
    holdsAll prog t hs' q = true := by
  obtain ⟨n, go⟩ := (holdsAll_iff ..).mp held
  clear held
  refine (holdsAll_iff ..).mpr ⟨n, ?_⟩
  induction n generalizing q with
  | zero =>
    obtain ⟨h, hm, pre⟩ := List.any_eq_true.mp go
    have pre := List.isPrefixOf_iff_prefix.mp pre
    obtain ⟨h', hm', up⟩ := cover h hm (Or.inl pre)
    exact List.any_eq_true.mpr ⟨h', hm', List.isPrefixOf_iff_prefix.mpr (up.trans pre)⟩
  | succ n ih =>
    simp only [holdsAll.go, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true] at go ⊢
    rcases go with pre | ⟨fs, all⟩
    · obtain ⟨h, hm, pre⟩ := List.any_eq_true.mp pre
      have pre := List.isPrefixOf_iff_prefix.mp pre
      obtain ⟨h', hm', up⟩ := cover h hm (Or.inl pre)
      exact Or.inl (List.any_eq_true.mpr ⟨h', hm', List.isPrefixOf_iff_prefix.mpr (up.trans pre)⟩)
    · refine Or.inr ⟨fs, fun f mem => ih (fun h hm rel => cover h hm ?_) (all f mem)⟩
      rcases rel with pre | pre
      · rcases List.prefix_concat_iff.mp pre with rfl | shorter
        · exact Or.inr (List.prefix_append _ _)
        · exact Or.inl shorter
      · exact Or.inr ((List.prefix_append _ _).trans pre)

end MojoGrimoire.Check
