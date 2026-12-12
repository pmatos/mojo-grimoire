import MojoGrimoire.Soundness.ListFragment

/-!
The second version of the fragment of functions with list locals: reading
and changing the elements of a list local. A function of the fragment may,
beside what the first version, `ListFunctions.v1`, admits:
- read an element `xs[i]` of one of its list variables, with any index of
  the fragment, wherever a scalar expression goes;
- use a scalar expression as a statement, and assign an element, `xs[i] = e`;
- add an element with an `xs.append(e)` statement;
- take one out with `xs.pop()` or `xs.pop(i)`, as a statement or as the
  whole initializer or assigned value of a scalar variable;
- assign a whole list a literal, and declare a list variable without a
  value.

An element is never passed to a `mut` parameter. The positions above
are the only places this fragment admits `pop`. A list variable is
otherwise named only as the argument of the standard library's `len`,
as in the first version.

`ListFunctions`, the fragment that `soundListFunctions` is about, is this
version, and every program of the first version is one of it
(`ListFunctions.v1.included`).
-/

namespace MojoGrimoire.Soundness

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Elab

namespace ListFunctions.v2

/-- Whether no argument among `args` of a call of `f` is an element of a
list that a function of the program `prog` named `f` takes `mut`. -/
def noElemMut (prog : Program) (f : Name) (args : List Expr) : Bool :=
  (findCallee prog f).all fun fd => (fd.params.zip args).all fun (prm, a) =>
    prm.conv != .mutable || !(a matches .place (.index ..))

mutual
/-- The scalar expressions of the fragment, in a function of the program
`prog` whose list variables are `L`: literals, variables that are no list
variable, an element of a list variable at an index of the fragment, a
call that runs no code of a struct, of the standard library's `len` of a
variable, or with arguments of the fragment, none of them an element
passed `mut`, and operators on expressions of the fragment. -/
def expr (prog : Program) (L : List Name) : Expr → Bool
  | .int _ | .bool _ => true
  | .place (.var x) => !L.contains x
  | .place (.index (.var x) i) => L.contains x && expr prog L i
  | .call f args => structFree prog f &&
      ((f == "len" && (findCallee prog "len").isNone && args matches [.place (.var _)]) ||
        noElemMut prog f args && exprs prog L args)
  | .unary _ a => expr prog L a
  | .binary _ a b => expr prog L a && expr prog L b
  | _ => false

/-- Whether each of the expressions `es` is an expression of the fragment. -/
def exprs (prog : Program) (L : List Name) : List Expr → Bool
  | [] => true
  | e :: es => expr prog L e && exprs prog L es
end

/-- A literal of the type `List[u]`, with `u` an `Int` or a `Bool`, whose
elements are expressions of the fragment. -/
def literal (prog : Program) (L : List Name) : Expr → Bool
  | .list (.list u) es => (u == .int || u == .bool) && exprs prog L es
  | _ => false

/-- A call of `pop` on a list variable, with no index or an index of the
fragment. -/
def pop (prog : Program) (L : List Name) : Expr → Bool
  | .method (.var x) "pop" [] => L.contains x
  | .method (.var x) "pop" [i] => L.contains x && expr prog L i
  | _ => false

/-- A call of `append` on a list variable with an element of the fragment,
or of `pop`, as a statement. -/
def change (prog : Program) (L : List Name) : Expr → Bool
  | .method (.var x) "append" [e] => L.contains x && expr prog L e
  | e => pop prog L e

/-- The declaration of a list variable of the type `t`: `List[u]`, with
`u` an `Int` or a `Bool`, with no value, or with a literal of that type
whose elements are expressions of the fragment. -/
def listDecl (prog : Program) (L : List Name) : Ty → Option Expr → Bool
  | .list u, none => u == .int || u == .bool
  | .list u, some (.list (.list u') es) => (u == .int || u == .bool) && u' == u && exprs prog L es
  | _, _ => false

mutual
/-- The statements of the fragment, in a function of the program `prog`
whose list variables are `L`. -/
def stmt (prog : Program) (L : List Name) : Stmt → Bool
  | .pass => true
  | .expr e => expr prog L e || change prog L e
  | .ret none => true
  | .ret (some e) => expr prog L e
  | .decl x t init =>
    if L.contains x then listDecl prog L t init
    else (t == .int || t == .bool) && init.all fun e => expr prog L e || pop prog L e
  | .assign (.var x) e =>
    if L.contains x then expr prog L e || literal prog L e else expr prog L e || pop prog L e
  | .assign (.index (.var x) i) e => L.contains x && expr prog L i && expr prog L e
  | .print args => exprs prog L args
  | .ifElse c yes no => expr prog L c && block prog L yes && block prog L no
  | .whileLoop c body => expr prog L c && block prog L body
  | _ => false

/-- A block of statements of the fragment. -/
def block (prog : Program) (L : List Name) : List Stmt → Bool
  | [] => true
  | s :: rest => stmt prog L s && block prog L rest
end

/-- A function of the fragment: it takes scalar parameters, none named
like one of its list variables, returns `None`, an `Int` or a `Bool`, has
no origin, and its body is in the fragment's grammar. -/
def function (prog : Program) (fd : FunDecl) : Bool :=
  fd.params.all (fun prm => scalarParam prm && !(listNamesBlock fd.body).contains prm.name) &&
    (fd.result == .noneType || fd.result == .int || fd.result == .bool) && fd.origin.isNone &&
    block prog (listNamesBlock fd.body) fd.body

end ListFunctions.v2

/-- The programs whose functions read and change the elements of their
list locals: functions of the fragment, in any number, beside structs that
declare no destructor and that elaboration leaves as they are. No call in
a function body runs code of a struct. -/
def ListFunctions.v2 (prog : Program) : Prop :=
  (∀ sd ∈ prog.structs, declaresDestructor sd = false ∧ elabStruct prog sd = sd) ∧
    ∀ fd ∈ prog.funs, ListFunctions.v2.function prog fd = true ∧ blockFree prog fd.body = true

/-- The fragment of functions with list locals, which reads and changes
their elements: the second version, `ListFunctions.v2`. -/
def ListFunctions : Program → Prop := ListFunctions.v2

namespace ListFunctions.v2

theorem exprs_eq_all (prog : Program) (L : List Name) (es : List Expr) :
    exprs prog L es = es.all (expr prog L) := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [exprs, ih]

/-- No argument of a scalar call is an element. -/
theorem noElemMut_scalar {prog : Program} {f : Name} {args : List Expr} (h : scalarArgs args = true) :
    noElemMut prog f args = true := by
  unfold noElemMut
  rw [Option.all_eq_true]
  intro fd _
  rw [List.all_eq_true]
  rintro ⟨prm, a⟩ mem
  rw [scalarArgs_eq_all, List.all_eq_true] at h
  have ha := h a (List.of_mem_zip mem).2
  clear mem
  cases a with
  | place p => cases p <;> first | (simp [scalarExpr] at ha; done) | simp
  | _ => simp

mutual
/-- A scalar expression of `ListFunctions.v1` is an expression of the
fragment. -/
theorem expr_of_avoids {prog : Program} {L : List Name} : (e : Expr) → scalarExpr e = true →
    callsFree prog e = true → avoids prog L e = true → expr prog L e = true
  | .int _, _, _, _ | .bool _, _, _, _ => by simp [expr]
  | .place (.var x), _, _, a => by simpa [expr, avoids] using a
  | .call f args, s, fr, a => by
    simp only [callsFree, Bool.and_eq_true] at fr
    simp only [avoids, Bool.and_eq_true, Bool.or_eq_true] at a
    simp only [expr, Bool.and_eq_true, Bool.or_eq_true]
    exact ⟨fr.1, a.imp id fun h =>
      ⟨noElemMut_scalar (scalarCall_args s), exprs_of_avoids args (scalarCall_args s) fr.2 h⟩⟩
  | .unary _ x, s, fr, a => by simpa [expr] using expr_of_avoids x s fr a
  | .binary _ x y, s, fr, a => by
    simp only [scalarExpr, Bool.and_eq_true] at s
    simp only [callsFree, Bool.and_eq_true] at fr
    simp only [avoids, Bool.and_eq_true] at a
    simp [expr, expr_of_avoids x s.1 fr.1 a.1, expr_of_avoids y s.2 fr.2 a.2]
  | .place (.field ..), s, _, _ | .place (.index ..), s, _, _ | .place (.transferred _), s, _, _
  | .str _, s, _, _ | .transfer _, s, _, _ | .copy _, s, _, _ | .method .., s, _, _ | .list .., s, _, _
  | .listInit .., s, _, _ | .withDrops .., s, _, _ | .temp .., s, _, _ | .funRef _, s, _, _
  | .callValue .., s, _, _ => by simp [scalarExpr] at s

/-- The scalar arguments of a call of `ListFunctions.v1` are expressions
of the fragment. -/
theorem exprs_of_avoids {prog : Program} {L : List Name} : (es : List Expr) → scalarArgs es = true →
    callsFreeArgs prog es = true → avoidsList prog L es = true → exprs prog L es = true
  | [], _, _, _ => rfl
  | e :: es, s, fr, a => by
    simp only [scalarArgs, Bool.and_eq_true] at s
    simp only [callsFreeArgs, Bool.and_eq_true] at fr
    simp only [avoidsList, Bool.and_eq_true] at a
    simp [exprs, expr_of_avoids e s.1 fr.1 a.1, exprs_of_avoids es s.2 fr.2 a.2]
end

mutual
/-- A statement of `ListFunctions.v1` whose calls run no code of a struct
is a statement of the fragment. -/
theorem stmt_of_list {prog : Program} {L : List Name} : (s : Stmt) → listStmt prog L s = true →
    stmtFree prog s = true → stmt prog L s = true
  | .pass, _, _ | .ret none, _, _ => rfl
  | .expr e, h, fr => by
    cases e with
    | call f args =>
      simp only [listStmt, Bool.and_eq_true] at h
      simp [stmt, expr_of_avoids _ h.1 fr h.2]
    | _ => simp [listStmt] at h
  | .ret (some e), h, fr => by
    simp only [listStmt, Bool.and_eq_true] at h
    simpa [stmt] using expr_of_avoids e h.1 fr h.2
  | .assign (.var x) e, h, fr => by
    simp only [listStmt, Bool.and_eq_true] at h
    have he := expr_of_avoids e h.1 fr h.2
    simp only [stmt, he, Bool.true_or, ite_self]
  | .decl x t init, h, fr => by
    simp only [listStmt] at h
    split at h
    · rename_i inNames
      have named : x ∈ L := by simpa using inNames
      obtain ⟨shape, avoid⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨u, es, rfl, rfl, elem, scalar, free⟩ := listInit_parts shape
      have avoidsElem := avoids_list (by simpa using avoid : avoids prog L (.list (.list u) es) = true)
      have all : exprs prog L es = true := by
        rw [exprs_eq_all, List.all_eq_true]
        exact fun e mem => expr_of_avoids e (scalar e mem) (free e mem) (avoidsElem e mem)
      rcases elem with rfl | rfl <;> simp [stmt, named, listDecl, all]
    · rename_i outsideNames
      have out : x ∉ L := by simpa using outsideNames
      obtain ⟨ty, expr⟩ := Bool.and_eq_true_iff.mp h
      have scalarTy : t = .int ∨ t = .bool := by
        simpa only [beq_iff_eq] using Bool.or_eq_true_iff.mp ty
      cases init with
      | none => rcases scalarTy with rfl | rfl <;> simp [stmt, out]
      | some e =>
        have initializer := Bool.and_eq_true_iff.mp (by simpa using expr : (scalarExpr e && avoids prog L e) = true)
        have he := expr_of_avoids e initializer.1 (by simpa [stmtFree] using fr) initializer.2
        rcases scalarTy with rfl | rfl <;> simp [stmt, out, he]
  | .print args, h, fr => by
    simp only [listStmt, List.all_eq_true, Bool.and_eq_true] at h
    simp only [stmtFree, List.all_eq_true] at fr
    simp only [stmt, exprs_eq_all, List.all_eq_true]
    exact fun e mem => expr_of_avoids e (h e mem).1 (fr e mem) (h e mem).2
  | .ifElse c y n, h, fr => by
    simp only [listStmt, Bool.and_eq_true] at h
    simp only [stmtFree, Bool.and_eq_true] at fr
    simp [stmt, expr_of_avoids c h.1.1.1 fr.1.1 h.1.1.2, block_of_list y h.1.2 fr.1.2,
      block_of_list n h.2 fr.2]
  | .whileLoop c b, h, fr => by
    simp only [listStmt, Bool.and_eq_true] at h
    simp only [stmtFree, Bool.and_eq_true] at fr
    simp [stmt, expr_of_avoids c h.1.1 fr.1 h.1.2, block_of_list b h.2 fr.2]
  | .assign (.field ..) _, h, _ | .assign (.index ..) _, h, _ | .assign (.transferred _) _, h, _
  | .refDecl .., h, _ | .discard _, h, _ | .drop _, h, _ | .dropIfPresent _, h, _ => by simp [listStmt] at h

/-- A block of `ListFunctions.v1` whose calls run no code of a struct is
a block of the fragment. -/
theorem block_of_list {prog : Program} {L : List Name} : (b : List Stmt) → listBlock prog L b = true →
    blockFree prog b = true → block prog L b = true
  | [], _, _ => rfl
  | s :: rest, h, fr => by
    simp only [listBlock, Bool.and_eq_true] at h
    simp only [blockFree, Bool.and_eq_true] at fr
    simp [block, stmt_of_list s h.1 fr.1, block_of_list rest h.2 fr.2]
end


/-- Every program that `ListFunctions` covers, the second version covers:
`ListFunctions` is the second version. -/
theorem contains : ∀ prog, ListFunctions prog → ListFunctions.v2 prog :=
  fun _ h => h

end ListFunctions.v2

/-- Every program of the first version of the fragment of list locals is a
program of `ListFunctions`, its second version. -/
theorem ListFunctions.v1.included : ∀ prog, ListFunctions.v1 prog → ListFunctions prog := by
  intro prog h
  show ListFunctions.v2 prog
  refine ⟨h.1, fun fd mem => ⟨?_, (h.2 fd mem).2⟩⟩
  have old := (h.2 fd mem).1
  simp only [listFun, Bool.and_eq_true] at old
  simp only [ListFunctions.v2.function, Bool.and_eq_true]
  exact ⟨old.1, ListFunctions.v2.block_of_list _ old.2 (h.2 fd mem).2⟩

end MojoGrimoire.Soundness
