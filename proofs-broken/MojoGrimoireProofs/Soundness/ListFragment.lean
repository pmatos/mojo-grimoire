import MojoGrimoire.Soundness.Statement

/-!
The first version of the fragment of functions with list locals,
`ListFunctions.v1`; `ListFunctions` is now its second version (module
`ListFragmentV2`). A function of the fragment
may declare locals of type `List[Int]` and `List[Bool]`, each from a
literal of scalar elements, or `List[u]()`, and read each through `len`.
Its statements are otherwise those of the scalar fragment.

A list variable may appear only where the proof covers it: as the one
argument of the standard library's `len`, which a call of `len` runs when
the program declares no function of that name. The function's list
variables are the names that its list declarations declare
(`listNamesBlock`). No parameter or scalar declaration has such a name,
and no other use of a variable in an expression names one (`avoids`).

The program may declare structs, as one of scalar functions may: none
declares a destructor, elaboration leaves each as it is, and no call in a
function body, the elements of a literal included, runs code of a struct.
-/

namespace MojoGrimoire.Soundness

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Elab

/-- Every expression avoids no variables. -/
theorem avoids_nil (prog : Program) : ∀ e : Expr, avoids prog [] e = true
  | .place (.var _) => rfl
  | .place (.field ..) | .place (.index ..) | .place (.transferred _) => rfl
  | .int _ | .bool _ | .str _ | .transfer _ | .copy _ | .method .. | .listInit .. | .withDrops ..
  | .temp .. => rfl
  | .call f args => by
    have : avoidsList prog [] args = true := by
      rw [avoidsList_eq_all, List.all_eq_true]
      exact fun e _ => avoids_nil prog e
    simp [avoids, this]
  | .unary _ a => by simp [avoids, avoids_nil prog a]
  | .binary _ a b => by simp [avoids, avoids_nil prog a, avoids_nil prog b]
  | .list _ es => by
    rw [avoids, avoidsList_eq_all, List.all_eq_true]
    exact fun e _ => avoids_nil prog e

mutual
/-- A statement of the scalar fragment is a statement of this fragment
with no list variables, and declares none. -/
theorem listStmt_of_scalar (prog : Program) : ∀ s : Stmt, scalarStmt s = true → listStmt prog [] s = true ∧ listNames s = []
  | .pass, _ => ⟨rfl, rfl⟩
  | .expr (.call f args), h => ⟨by simp only [scalarStmt] at h; simpa [listStmt, avoids_nil] using h, rfl⟩
  | .ret none, _ => ⟨rfl, rfl⟩
  | .ret (some e), h => ⟨by simp only [scalarStmt] at h; simpa [listStmt, avoids_nil] using h, rfl⟩
  | .decl x t init, h => by
    simp only [scalarStmt, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    refine ⟨?_, ?_⟩
    · simp only [listStmt, List.contains_nil, Bool.false_eq_true, ite_false, Bool.and_eq_true,
        Bool.or_eq_true, beq_iff_eq, avoids_nil, Bool.and_true]
      exact h
    · rcases h.1 with rfl | rfl <;> rfl
  | .assign (.var x) e, h => ⟨by simp only [scalarStmt] at h; simpa [listStmt, avoids_nil] using h, rfl⟩
  | .print args, h => ⟨by simp only [scalarStmt] at h; simpa [listStmt, avoids_nil] using h, rfl⟩
  | .ifElse c yes no, h => by
    simp only [scalarStmt, Bool.and_eq_true] at h
    have hy := listBlock_of_scalar prog yes h.1.2
    have hn := listBlock_of_scalar prog no h.2
    exact ⟨by simp [listStmt, h.1.1, avoids_nil, hy.1, hn.1], by simp [listNames, hy.2, hn.2]⟩
  | .whileLoop c body, h => by
    simp only [scalarStmt, Bool.and_eq_true] at h
    have hb := listBlock_of_scalar prog body h.2
    exact ⟨by simp [listStmt, h.1, avoids_nil, hb.1], by simp [listNames, hb.2]⟩

/-- A block of the scalar fragment is a block of this fragment with no
list variables, and declares none. -/
theorem listBlock_of_scalar (prog : Program) : ∀ b : List Stmt, scalarBlock b = true →
    listBlock prog [] b = true ∧ listNamesBlock b = []
  | [], _ => ⟨rfl, rfl⟩
  | s :: rest, h => by
    simp only [scalarBlock, Bool.and_eq_true] at h
    have hs := listStmt_of_scalar prog s h.1
    have hr := listBlock_of_scalar prog rest h.2
    exact ⟨by simp [listBlock, hs.1, hr.1], by simp [listNamesBlock, hs.2, hr.2]⟩
end

/-- A program of scalar functions is a program of this fragment. -/
theorem ScalarFunctions.lists {prog : Program} (h : ScalarFunctions prog) : ListFunctions.v1 prog := by
  have body : ∀ fd ∈ prog.funs, listBlock prog [] fd.body = true ∧ listNamesBlock fd.body = [] :=
    fun fd mem => listBlock_of_scalar prog _ (scalarFun_parts (h.2 fd mem).1).2.2
  refine ⟨h.1, fun fd mem => ⟨?_, (h.2 fd mem).2⟩⟩
  have scalar := (h.2 fd mem).1
  simp only [scalarFun, Bool.and_eq_true, List.all_eq_true] at scalar
  simp only [listFun, (body fd mem).2, (body fd mem).1, Bool.and_eq_true, List.all_eq_true,
    List.contains_nil, Bool.not_false, Bool.and_true]
  exact ⟨⟨scalar.1.1.1, scalar.1.1.2⟩, scalar.1.2⟩

end MojoGrimoire.Soundness
