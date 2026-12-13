import MojoGrimoireProofs.Check.ElaborationFrame

/-!
The `self` of an initializer is the caller's storage under construction,
so its elaboration never destroys any part of it: no slot that the
initializer owns has `self` as its root. A statement simulation that keeps
the record of every binding rooting no owned slot therefore keeps `self`.
-/

namespace MojoGrimoire.Check.ReceiverPreservation

open MojoGrimoire.Core MojoGrimoire.Elab ElaborationFrame

theorem mem_union {α : Type} [BEq α] {a b : List α} {x : α} (h : x ∈ union a b) : x ∈ a ∨ x ∈ b := by
  simp only [union, List.mem_append, List.mem_filter] at h
  exact h.imp id (·.1)

theorem mem_union_left {α : Type} [BEq α] {a b : List α} {x : α} (h : x ∈ a) : x ∈ union a b :=
  List.mem_append_left _ h

theorem place_mem_union_right {a b : List Place} {x : Place} (h : x ∈ b) : x ∈ union a b := by
  haveI : LawfulBEq Place := {eq_of_beq := (Place.beq_iff _ _).mp, rfl := (Place.beq_iff _ _).mpr rfl}
  by_cases inA : x ∈ a
  · exact mem_union_left inA
  · exact List.mem_append_right _ (List.mem_filter.mpr ⟨h, by simpa using inA⟩)

theorem mem_declaredBlock_append (xs ys : List Stmt) (q : Place) (h : q ∈ declaredBlock (xs ++ ys)) :
    q ∈ declaredBlock xs ∨ q ∈ declaredBlock ys := by
  induction xs with
  | nil => exact .inr h
  | cons s rest ih =>
    simp only [List.cons_append, declaredBlock] at h ⊢
    rcases mem_union h with left | right
    · exact .inl (mem_union_left left)
    · rcases ih right with a | b
      · exact .inl (place_mem_union_right a)
      · exact .inr b

theorem declared_tempDecls (ds : List (Nat × Ty)) (q : Place) (mem : q ∈ declaredBlock (tempDecls ds)) :
    ∃ n, q = .var (tempName n) := by
  induction ds with
  | nil => simp [tempDecls, declaredBlock] at mem
  | cons d rest ih =>
    simp only [tempDecls, List.map_cons, List.reverse_cons] at mem
    rcases mem_declaredBlock_append _ _ _ mem with left | right
    · exact ih left
    · simp only [declaredBlock, declared, union] at right
      split at right
      · exact ⟨d.1, by simpa using right⟩
      · cases right

mutual
/-- A destruction slot that a statement declares once its temporaries are
named is a slot that the statement itself declares, or a temporary's. -/
theorem declared_tempStmt (p : Program) (env : TyEnv) (k : Nat) (s : Stmt) (q : Place)
    (mem : q ∈ declaredBlock (tempStmt p env k s).1) : q ∈ declared s ∨ ∃ n, q = .var (tempName n) := by
  match s with
  | .decl x t (some e) =>
    simp only [tempStmt, withTemps] at mem
    rcases mem_declaredBlock_append _ _ _ mem with left | right
    · exact .inr (declared_tempDecls _ q left)
    · left; simpa [declaredBlock, declared, union] using right
  | .decl x t none => left; simpa [tempStmt, declaredBlock, declared, union] using mem
  | .refDecl x e | .expr e | .discard e | .ret (some e) =>
    simp only [tempStmt, withTemps] at mem
    rcases mem_declaredBlock_append _ _ _ mem with left | right
    · exact .inr (declared_tempDecls _ q left)
    · simp [declaredBlock, declared, union] at right
  | .assign a e =>
    simp only [tempStmt, withTemps] at mem
    rcases mem_declaredBlock_append _ _ _ mem with left | right
    · exact .inr (declared_tempDecls _ q left)
    · simp [declaredBlock, declared, union] at right
  | .print args =>
    simp only [tempStmt, withTemps] at mem
    rcases mem_declaredBlock_append _ _ _ mem with left | right
    · exact .inr (declared_tempDecls _ q left)
    · simp [declaredBlock, declared, union] at right
  | .ret none | .pass | .loopExit _ | .drop _ | .dropIfPresent _ =>
    simp [tempStmt, declaredBlock, declared, union] at mem
  | .ifElse c a b =>
    simp only [tempStmt] at mem
    rcases mem_declaredBlock_append _ _ _ mem with left | right
    · exact .inr (declared_tempDecls _ q left)
    · simp only [declaredBlock, declared, union, List.append_nil, List.filter_nil] at right
      rcases mem_union right with ra | rb
      · rcases declared_tempBlock p _ _ a q ra with h | h
        · exact .inl (mem_union_left h)
        · exact .inr h
      · rcases declared_tempBlock p _ _ b q rb with h | h
        · exact .inl (place_mem_union_right h)
        · exact .inr h
  | .whileLoop c body =>
    simp only [tempStmt] at mem
    rcases mem_declaredBlock_append _ _ _ mem with left | right
    · exact .inr (declared_tempDecls _ q left)
    · simp only [declaredBlock, declared, union, List.append_nil, List.filter_nil] at right
      exact declared_tempBlock p _ _ body q right
termination_by structural s

theorem declared_tempBlock (p : Program) (env : TyEnv) (k : Nat) (b : List Stmt) (q : Place)
    (mem : q ∈ declaredBlock (tempBlock p env k b).1) : q ∈ declaredBlock b ∨ ∃ n, q = .var (tempName n) := by
  match b with
  | [] => simp [tempBlock, declaredBlock] at mem
  | s :: rest =>
    simp only [tempBlock] at mem
    rcases mem_declaredBlock_append _ _ _ mem with left | right
    · rcases declared_tempStmt p env k s q left with h | h
      · exact .inl (by simp only [declaredBlock]; exact mem_union_left h)
      · exact .inr h
    · rcases declared_tempBlock p _ _ rest q right with h | h
      · exact .inl (by simp only [declaredBlock]; exact place_mem_union_right h)
      · exact .inr h
termination_by structural b
end

theorem self_not_temp (n : Nat) : tempName n ≠ "self" := by
  intro eq
  have h := isTempName_tempName n
  rw [eq] at h
  simp [isTempName] at h

/-- No slot that an elaborated initializer owns has `self` as its root,
when every parameter named `self` is `out` and its body declares no slot
named `self`. -/
theorem init_unrooted (p : Program) (fd : FunDecl)
    (selfOut : ∀ prm ∈ fd.params, prm.name = "self" → prm.conv = .out)
    (fresh : Place.var "self" ∉ declaredBlock fd.body) :
    ∀ q ∈ union (ownedParams fd.params).reverse (declaredBlock (tempBlock p (paramEnv fd.params) 0 fd.body).1).reverse,
      (splitPlace q).1 ≠ "self" := by
  intro q mem root
  rcases mem_union mem with param | decl
  · simp only [List.mem_reverse, ownedParams, paramSlots, List.mem_map, List.mem_filter] at param
    obtain ⟨prm, ⟨inParams, kind⟩, rfl⟩ := param
    have out := selfOut prm inParams root
    simp [out] at kind
  · obtain ⟨x, rfl⟩ := declaredBlock_roots _ q (List.mem_reverse.mp decl)
    change x = "self" at root
    subst root
    rcases declared_tempBlock p _ 0 fd.body _ (List.mem_reverse.mp decl) with source | ⟨n, eq⟩
    · exact fresh source
    · exact self_not_temp n (Place.var.inj eq).symm

end MojoGrimoire.Check.ReceiverPreservation
