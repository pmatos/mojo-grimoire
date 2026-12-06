import MojoGrimoire.Soundness.Statement

/-!
The fragment of functions with list locals. A function of the fragment
may declare locals of type `List[Int]` and `List[Bool]`, each from a
literal of scalar elements, or `List[u]()`, and read each through `len`.
Its statements are otherwise those of the scalar fragment.

A list variable may appear only where the proof covers it: as the one
argument of `len`. The function's list variables are the names that its
list declarations declare (`listNames`). No parameter, scalar declaration
or assignment has such a name, and no other use of a variable in an
expression names one (`avoids`). A program whose functions declare list
locals declares no function named `len`, so `len` of a list variable is
always the standard library's.
-/

namespace MojoGrimoire.Soundness

open MojoGrimoire.Core MojoGrimoire.Check

mutual
/-- Whether the expression `e` names none of the variables `L` but as the
one argument of a call of `len`. -/
def avoids (L : List Name) : Expr → Bool
  | .place (.var x) => !L.contains x
  | .call f args => (f == "len" && args matches [.place (.var _)]) || avoidsList L args
  | .unary _ a => avoids L a
  | .binary _ a b => avoids L a && avoids L b
  | .list _ es => avoidsList L es
  | _ => true

/-- Whether each of the expressions `es` avoids the variables `L`. -/
def avoidsList (L : List Name) : List Expr → Bool
  | [] => true
  | e :: es => avoids L e && avoidsList L es
end

/-- Each of a list of expressions avoids the variables `L` when the list
does. -/
theorem avoidsList_eq_all (L : List Name) (es : List Expr) : avoidsList L es = es.all (avoids L) := by
  induction es with
  | nil => rfl
  | cons e rest ih => simp [avoidsList, ih]

/-- Every expression avoids no variables. -/
theorem avoids_nil : ∀ e : Expr, avoids [] e = true
  | .place (.var _) => rfl
  | .place (.field ..) | .place (.index ..) | .place (.transferred _) => rfl
  | .int _ | .bool _ | .str _ | .transfer _ | .copy _ | .method .. | .listInit .. | .withDrops ..
  | .temp .. => rfl
  | .call f args => by
    have : avoidsList [] args = true := by
      rw [avoidsList_eq_all, List.all_eq_true]
      exact fun e _ => avoids_nil e
    simp [avoids, this]
  | .unary _ a => by simp [avoids, avoids_nil a]
  | .binary _ a b => by simp [avoids, avoids_nil a, avoids_nil b]
  | .list _ es => by
    rw [avoids, avoidsList_eq_all, List.all_eq_true]
    exact fun e _ => avoids_nil e

/-- The initializer of a list declaration of the type `t` in the
fragment: a literal of the type `List[u]`, with `u` an `Int` or a `Bool`,
of scalar elements, or none for `List[u]()`. -/
def listInit : Ty → Option Expr → Bool
  | .list u, some (.list (.list u') es) => (u == .int || u == .bool) && u' == u && es.all scalarExpr
  | _, _ => false

mutual
/-- The statements of the fragment, in a function whose list variables
are `L`: those of the scalar fragment, whose expressions avoid `L`, and
the declarations of the list variables. -/
def listStmt (L : List Name) : Stmt → Bool
  | .pass => true
  | .expr (.call f args) => scalarExpr (.call f args) && avoids L (.call f args)
  | .ret none => true
  | .ret (some e) => scalarExpr e && avoids L e
  | .decl x t init =>
    if L.contains x then listInit t init && init.all (avoids L)
    else (t == .int || t == .bool) && init.all fun e => scalarExpr e && avoids L e
  | .assign (.var x) e => !L.contains x && scalarExpr e && avoids L e
  | .print args => args.all fun e => scalarExpr e && avoids L e
  | .ifElse c yes no => scalarExpr c && avoids L c && listBlock L yes && listBlock L no
  | .whileLoop c body => scalarExpr c && avoids L c && listBlock L body
  | _ => false

/-- A block of statements of the fragment. -/
def listBlock (L : List Name) : List Stmt → Bool
  | [] => true
  | s :: rest => listStmt L s && listBlock L rest
end

mutual
/-- The names that the list declarations of the statement `s` declare. -/
def listNames : Stmt → List Name
  | .decl x (.list _) _ => [x]
  | .ifElse _ yes no => listNamesBlock yes ++ listNamesBlock no
  | .whileLoop _ body => listNamesBlock body
  | _ => []

/-- The names that the list declarations of the block `b` declare. -/
def listNamesBlock : List Stmt → List Name
  | [] => []
  | s :: rest => listNames s ++ listNamesBlock rest
end

/-- A function of the fragment: it takes scalar parameters, none named
like one of its list variables, returns `None`, an `Int` or a `Bool`, has
no origin, and its body is in the fragment's grammar. -/
def listFun (fd : FunDecl) : Bool :=
  fd.params.all (fun prm => scalarParam prm && !(listNamesBlock fd.body).contains prm.name) &&
    (fd.result == .noneType || fd.result == .int || fd.result == .bool) && fd.origin.isNone &&
    listBlock (listNamesBlock fd.body) fd.body

/-- A program with no structs whose functions are all functions of the
fragment, in any number. When one of them declares a list local, the
program declares no function named `len`. -/
def ListFunctions (prog : Program) : Prop :=
  prog.structs = [] ∧ (∀ fd ∈ prog.funs, listFun fd = true) ∧
    ((∃ fd ∈ prog.funs, listNamesBlock fd.body ≠ []) → findCallee prog "len" = none)

/-- A function of the fragment takes scalar parameters, none named like
one of its list variables, returns no reference and has a body in the
fragment's grammar. -/
theorem listFun_parts {fd : FunDecl} (h : listFun fd = true) :
    (∀ prm ∈ fd.params, scalarParam prm = true) ∧
    (∀ prm ∈ fd.params, prm.name ∉ listNamesBlock fd.body) ∧ fd.origin = none ∧
    listBlock (listNamesBlock fd.body) fd.body = true := by
  simp only [listFun, Bool.and_eq_true, List.all_eq_true, Option.isNone_iff_eq_none,
    Bool.not_eq_true'] at h
  refine ⟨fun prm mem => (h.1.1.1 prm mem).1, fun prm mem inL => ?_, h.1.2, h.2⟩
  have out := (h.1.1.1 prm mem).2
  simp [inL] at out

/-- An expression statement of the fragment is a call that avoids the
list variables. -/
theorem listStmt_expr {L : List Name} {e : Expr} (h : listStmt L (.expr e) = true) :
    ∃ f args, e = .call f args ∧ scalarExpr (.call f args) = true ∧ avoids L (.call f args) = true := by
  cases e with
  | call f args =>
    simp only [listStmt, Bool.and_eq_true] at h
    exact ⟨f, args, rfl, h.1, h.2⟩
  | _ => simp [listStmt] at h

/-- The initializer of a list declaration of the fragment is a literal of
the declared type `List[u]`, with `u` an `Int` or a `Bool`, of scalar
elements. -/
theorem listInit_parts {t : Ty} {init : Option Expr} (h : listInit t init = true) :
    ∃ u es, t = .list u ∧ init = some (.list (.list u) es) ∧ (u = .int ∨ u = .bool) ∧
      ∀ e ∈ es, scalarExpr e = true := by
  match t, init, h with
  | .list u, some (.list (.list u') es), h =>
    simp only [listInit, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.all_eq_true] at h
    obtain ⟨⟨elem, eq⟩, scalar⟩ := h
    subst eq
    exact ⟨_, es, rfl, rfl, elem, scalar⟩

/-- The elements of a literal that avoids the list variables avoid them. -/
theorem avoids_list {L : List Name} {t : Ty} {es : List Expr} (h : avoids L (.list t es) = true) :
    ∀ e ∈ es, avoids L e = true := by
  rw [avoids, avoidsList_eq_all, List.all_eq_true] at h
  exact h

mutual
/-- A statement of the scalar fragment is a statement of this fragment
with no list variables, and declares none. -/
theorem listStmt_of_scalar : ∀ s : Stmt, scalarStmt s = true → listStmt [] s = true ∧ listNames s = []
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
    have hy := listBlock_of_scalar yes h.1.2
    have hn := listBlock_of_scalar no h.2
    exact ⟨by simp [listStmt, h.1.1, avoids_nil, hy.1, hn.1], by simp [listNames, hy.2, hn.2]⟩
  | .whileLoop c body, h => by
    simp only [scalarStmt, Bool.and_eq_true] at h
    have hb := listBlock_of_scalar body h.2
    exact ⟨by simp [listStmt, h.1, avoids_nil, hb.1], by simp [listNames, hb.2]⟩

/-- A block of the scalar fragment is a block of this fragment with no
list variables, and declares none. -/
theorem listBlock_of_scalar : ∀ b : List Stmt, scalarBlock b = true →
    listBlock [] b = true ∧ listNamesBlock b = []
  | [], _ => ⟨rfl, rfl⟩
  | s :: rest, h => by
    simp only [scalarBlock, Bool.and_eq_true] at h
    have hs := listStmt_of_scalar s h.1
    have hr := listBlock_of_scalar rest h.2
    exact ⟨by simp [listBlock, hs.1, hr.1], by simp [listNamesBlock, hs.2, hr.2]⟩
end

/-- A program of scalar functions is a program of this fragment. -/
theorem ScalarFunctions.lists {prog : Program} (h : ScalarFunctions prog) : ListFunctions prog := by
  have body : ∀ fd ∈ prog.funs, listBlock [] fd.body = true ∧ listNamesBlock fd.body = [] :=
    fun fd mem => listBlock_of_scalar _ (scalarFun_parts (h.2 fd mem)).2.2
  refine ⟨h.1, fun fd mem => ?_, fun ⟨fd, mem, named⟩ => absurd (body fd mem).2 named⟩
  have scalar := h.2 fd mem
  simp only [scalarFun, Bool.and_eq_true, List.all_eq_true] at scalar
  simp only [listFun, (body fd mem).2, (body fd mem).1, Bool.and_eq_true, List.all_eq_true,
    List.contains_nil, Bool.not_false, Bool.and_true]
  exact ⟨⟨scalar.1.1.1, scalar.1.1.2⟩, scalar.1.2⟩

end MojoGrimoire.Soundness
