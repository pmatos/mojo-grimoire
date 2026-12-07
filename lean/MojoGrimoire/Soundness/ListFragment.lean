import MojoGrimoire.Soundness.Statement

/-!
The fragment of functions with list locals. A function of the fragment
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

mutual
/-- Whether the expression `e`, a scalar expression or a literal of them,
names none of the variables `L` but as the one argument of the standard
library's `len`, in the program `prog`. It says nothing of any other
expression, such as `xs[i]` or `xs^`: the grammar that uses it excludes
them (`listStmt`). -/
def avoids (prog : Program) (L : List Name) : Expr → Bool
  | .place (.var x) => !L.contains x
  | .call f args => (f == "len" && (findCallee prog "len").isNone && args matches [.place (.var _)]) ||
      avoidsList prog L args
  | .unary _ a => avoids prog L a
  | .binary _ a b => avoids prog L a && avoids prog L b
  | .list _ es => avoidsList prog L es
  | _ => true

/-- Whether each of the expressions `es` avoids the variables `L`. -/
def avoidsList (prog : Program) (L : List Name) : List Expr → Bool
  | [] => true
  | e :: es => avoids prog L e && avoidsList prog L es
end

/-- Each of a list of expressions avoids the variables `L` when the list
does. -/
theorem avoidsList_eq_all (prog : Program) (L : List Name) (es : List Expr) :
    avoidsList prog L es = es.all (avoids prog L) := by
  induction es with
  | nil => rfl
  | cons e rest ih => simp [avoidsList, ih]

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

/-- The initializer of a list declaration of the type `t` in the
fragment: a literal of the type `List[u]`, with `u` an `Int` or a `Bool`,
of scalar elements whose calls run no code of a struct of the program
`prog` (`callsFree`), or none for `List[u]()`. -/
def listInit (prog : Program) : Ty → Option Expr → Bool
  | .list u, some (.list (.list u') es) =>
    (u == .int || u == .bool) && u' == u && es.all fun e => scalarExpr e && callsFree prog e
  | _, _ => false

mutual
/-- The statements of the fragment, in a function of the program `prog`
whose list variables are `L`: those of the scalar fragment, whose expressions avoid `L`, and
the declarations of the list variables. -/
def listStmt (prog : Program) (L : List Name) : Stmt → Bool
  | .pass => true
  | .expr (.call f args) => scalarExpr (.call f args) && avoids prog L (.call f args)
  | .ret none => true
  | .ret (some e) => scalarExpr e && avoids prog L e
  | .decl x t init =>
    if L.contains x then listInit prog t init && init.all (avoids prog L)
    else (t == .int || t == .bool) && init.all fun e => scalarExpr e && avoids prog L e
  | .assign (.var _) e => scalarExpr e && avoids prog L e
  | .print args => args.all fun e => scalarExpr e && avoids prog L e
  | .ifElse c yes no => scalarExpr c && avoids prog L c && listBlock prog L yes && listBlock prog L no
  | .whileLoop c body => scalarExpr c && avoids prog L c && listBlock prog L body
  | _ => false

/-- A block of statements of the fragment. -/
def listBlock (prog : Program) (L : List Name) : List Stmt → Bool
  | [] => true
  | s :: rest => listStmt prog L s && listBlock prog L rest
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
def listFun (prog : Program) (fd : FunDecl) : Bool :=
  fd.params.all (fun prm => scalarParam prm && !(listNamesBlock fd.body).contains prm.name) &&
    (fd.result == .noneType || fd.result == .int || fd.result == .bool) && fd.origin.isNone &&
    listBlock prog (listNamesBlock fd.body) fd.body

/-- A program whose functions are all functions of the fragment, in any
number, beside structs that declare no destructor and that elaboration
leaves as they are, as in a program of scalar functions. No call in a
function body runs code of a struct (`blockFree`, and `listInit` for the
elements of a literal). -/
def ListFunctions (prog : Program) : Prop :=
  (∀ sd ∈ prog.structs, declaresDestructor sd = false ∧ elabStruct prog sd = sd) ∧
    ∀ fd ∈ prog.funs, listFun prog fd = true ∧ blockFree prog fd.body = true

/-- A function of the fragment takes scalar parameters, none named like
one of its list variables, returns no reference and has a body in the
fragment's grammar. -/
theorem listFun_parts {prog : Program} {fd : FunDecl} (h : listFun prog fd = true) :
    (∀ prm ∈ fd.params, scalarParam prm = true) ∧
    (∀ prm ∈ fd.params, prm.name ∉ listNamesBlock fd.body) ∧ fd.origin = none ∧
    listBlock prog (listNamesBlock fd.body) fd.body = true := by
  simp only [listFun, Bool.and_eq_true, List.all_eq_true, Option.isNone_iff_eq_none,
    Bool.not_eq_true'] at h
  refine ⟨fun prm mem => (h.1.1.1 prm mem).1, fun prm mem inL => ?_, h.1.2, h.2⟩
  have out := (h.1.1.1 prm mem).2
  simp [inL] at out

/-- An expression statement of the fragment is a call that avoids the
list variables. -/
theorem listStmt_expr {prog : Program} {L : List Name} {e : Expr} (h : listStmt prog L (.expr e) = true) :
    ∃ f args, e = .call f args ∧ scalarExpr (.call f args) = true ∧ avoids prog L (.call f args) = true := by
  cases e with
  | call f args =>
    simp only [listStmt, Bool.and_eq_true] at h
    exact ⟨f, args, rfl, h.1, h.2⟩
  | _ => simp [listStmt] at h

/-- The initializer of a list declaration of the fragment is a literal of
the declared type `List[u]`, with `u` an `Int` or a `Bool`, of scalar
elements whose calls run no code of a struct. -/
theorem listInit_parts {prog : Program} {t : Ty} {init : Option Expr} (h : listInit prog t init = true) :
    ∃ u es, t = .list u ∧ init = some (.list (.list u) es) ∧ (u = .int ∨ u = .bool) ∧
      (∀ e ∈ es, scalarExpr e = true) ∧ ∀ e ∈ es, callsFree prog e = true := by
  match t, init, h with
  | .list u, some (.list (.list u') es), h =>
    simp only [listInit, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.all_eq_true] at h
    obtain ⟨⟨elem, eq⟩, scalar⟩ := h
    subst eq
    exact ⟨_, es, rfl, rfl, elem, fun e mem => (scalar e mem).1, fun e mem => (scalar e mem).2⟩

/-- The elements of a literal that avoids the list variables avoid them. -/
theorem avoids_list {prog : Program} {L : List Name} {t : Ty} {es : List Expr} (h : avoids prog L (.list t es) = true) :
    ∀ e ∈ es, avoids prog L e = true := by
  rw [avoids, avoidsList_eq_all, List.all_eq_true] at h
  exact h

/-- A declaration of the fragment is a list declaration, of a list
variable, whose elements' calls run no code of a struct, or a scalar
declaration whose initializer, if any, is a scalar expression. -/
theorem listStmt_decl {prog : Program} {L : List Name} {x : Name} {t : Ty} {init : Option Expr}
    (h : listStmt prog L (.decl x t init) = true) :
    (x ∈ L ∧ ∃ u es, t = .list u ∧ init = some (.list (.list u) es) ∧ (u = .int ∨ u = .bool) ∧
      (∀ e ∈ es, scalarExpr e = true) ∧ (∀ e ∈ es, callsFree prog e = true) ∧
      ∀ e ∈ es, avoids prog L e = true) ∨
    (x ∉ L ∧ (t = .int ∨ t = .bool) ∧ ∀ e, init = some e → scalarExpr e = true ∧ avoids prog L e = true) := by
  simp only [listStmt] at h
  split at h
  · rename_i named
    obtain ⟨shape, avoid⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨u, es, rfl, rfl, elem, elems, free⟩ := listInit_parts shape
    exact .inl ⟨by simpa using named, u, es, rfl, rfl, elem, elems, free, avoids_list (by simpa using avoid)⟩
  · rename_i out
    obtain ⟨ty, expr⟩ := Bool.and_eq_true_iff.mp h
    refine .inr ⟨by simpa using out, by simpa only [beq_iff_eq] using Bool.or_eq_true_iff.mp ty, ?_⟩
    rintro e rfl
    simpa using expr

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
theorem ScalarFunctions.lists {prog : Program} (h : ScalarFunctions prog) : ListFunctions prog := by
  have body : ∀ fd ∈ prog.funs, listBlock prog [] fd.body = true ∧ listNamesBlock fd.body = [] :=
    fun fd mem => listBlock_of_scalar prog _ (scalarFun_parts (h.2 fd mem).1).2.2
  refine ⟨h.1, fun fd mem => ⟨?_, (h.2 fd mem).2⟩⟩
  have scalar := (h.2 fd mem).1
  simp only [scalarFun, Bool.and_eq_true, List.all_eq_true] at scalar
  simp only [listFun, (body fd mem).2, (body fd mem).1, Bool.and_eq_true, List.all_eq_true,
    List.contains_nil, Bool.not_false, Bool.and_true]
  exact ⟨⟨scalar.1.1.1, scalar.1.1.2⟩, scalar.1.2⟩

end MojoGrimoire.Soundness
