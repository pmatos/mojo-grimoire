import MojoGrimoire.Soundness.StructOperands

/-!
The fragment of functions with `read` struct parameters. Its programs are
those of the first version of the fragment of list locals,
`ListFunctions.v1`, with five more forms:

- a function may take `read` parameters of a struct type of the program
  that is not used by value (`structParam`);
- a read of an `Int` or a `Bool` field of such a parameter, `p.f` or
  `p.f.g`, may stand wherever a scalar operand goes (`fieldRead`);
- a construction `S(args)` of a struct that is `@fieldwise_init`,
  declares no `__init__`, is not used by value and has fields of type
  `Int`, `Bool` or a struct (`constructs`), may be an argument of a call or
  of another construction;
- an element `xs[i]` of a list variable, at any scalar index of the
  fragment, may be read wherever a scalar operand goes but as the argument
  of a `mut` parameter (`opListUses`);
- a list variable may change: it may be declared without a value
  (`opBlankListDecl`), assigned a list literal of scalar elements
  (`opListLiteralValue`), have an element assigned, `xs[i] = e`, have an
  element added by an `xs.append(e)` statement, or have one taken out by
  `xs.pop()` or `xs.pop(i)`, as a statement or as the whole initializer or
  assigned value of a scalar variable (`opListPop`, `opListMutation`).

A print statement may interleave string literals and scalar expressions.
A scalar expression may be evaluated on a line of its own. A struct
parameter is named only as the variable of a field read: no
expression uses it as a variable, no call names it, and no statement
declares or assigns a variable of its name.

A function may bind a reference, `ref r = y`, to a variable `y` that is
neither a list variable nor a struct parameter, read through it in any
operand, pass it to a `mut` parameter, and write through it, `r = e`,
with a scalar operand `e`. A reference is not declared otherwise, and no
pinned fragment has the form yet.

This grammar, `opExpr`, `opArg`, `opStmt` and the fragment
`OpFunctions`, is the one the soundness lemmas share, and it is not
pinned. A pinned fragment states its own definitions and is proved
included in it, so the grammar widens without changing a pinned
statement.
-/

namespace MojoGrimoire.Soundness

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Elab

/-- A list literal of the declared type. Its elements are expressions of
this fragment that use list locals only where the grammar allows them. -/
def opListInit (prog : Program) (L R : List Name) (P : List (Name × Ty)) : Ty → Option Expr → Bool
  | .list u, some (.list (.list u') es) =>
    (u == .int || u == .bool) && u' == u && es.all fun e => opExpr prog P e && opListUses prog L R e
  | _, _ => false

/-- A scalar list mutation may use one scalar argument from the shared
operand grammar, including an index read. -/
def opListPop (prog : Program) (L R : List Name) (P : List (Name × Ty)) : Expr → Bool
  | .method (.var x) "pop" [] => L.contains x && (P.lookup x).isNone
  | .method (.var x) "pop" [i] =>
      L.contains x && (P.lookup x).isNone && opExpr prog P i && opListUses prog L R i
  | _ => false

/-- A list mutation that can appear as a statement: appending one
element, or either pop overload. -/
def opListMutation (prog : Program) (L R : List Name) (P : List (Name × Ty)) : Expr → Bool
  | .method (.var x) "append" [e] =>
      L.contains x && (P.lookup x).isNone && opExpr prog P e && opListUses prog L R e
  | e => opListPop prog L R P e

/-- A whole list value admitted as an assignment to an ordinary list local. -/
def opListLiteralValue (prog : Program) (L R : List Name) (P : List (Name × Ty)) : Expr → Bool
  | .list (.list u) es => (u == .int || u == .bool) && es.all fun e => opExpr prog P e && opListUses prog L R e
  | _ => false

theorem opListLiteralValue_parts {prog : Program} {L R : List Name} {P : List (Name × Ty)} {e : Expr}
    (h : opListLiteralValue prog L R P e = true) :
    ∃ u es, e = .list (.list u) es ∧ (u = .int ∨ u = .bool) ∧
      (∀ a ∈ es, opListUses prog L R a = true) ∧ ∀ a ∈ es, opExpr prog P a = true := by
  match e, h with
  | .list (.list u) es, h =>
    simp only [opListLiteralValue, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.all_eq_true] at h
    exact ⟨u, es, rfl, h.1, fun a mem => (h.2 a mem).2, fun a mem => (h.2 a mem).1⟩

/-- A list declaration without an initializer still declares a list of scalars. -/
def opBlankListDecl : Ty → Option Expr → Bool
  | .list u, none => u == .int || u == .bool
  | _, _ => false

theorem opBlankListDecl_parts {t : Ty} {init : Option Expr} (h : opBlankListDecl t init = true) :
    ∃ u, t = .list u ∧ init = none ∧ (u = .int ∨ u = .bool) := by
  match t, init, h with
  | .list u, none, h => exact ⟨u, rfl, rfl, by simpa [opBlankListDecl] using h⟩

mutual
/-- Statements of the shared fragment. List changes are statements,
except that pop may be the whole value of a scalar declaration or
assignment. The scalar operands never change a list local. A reference
`ref r = y` binds a name of `R` to a variable `y` that is neither a list
nor a struct parameter; operands may read it and pass it `mut`
(`opListUses`), `r = e` writes a scalar operand through it, and no other
statement declares it. -/
def opStmt (prog : Program) (L R : List Name) (P : List (Name × Ty)) : Stmt → Bool
  | .pass => true
  | .expr e => (opExpr prog P e && opListUses prog L R e) || opListMutation prog L R P e
  | .ret none => true
  | .ret (some e) => opExpr prog P e && opListUses prog L R e
  | .decl x t init =>
    (P.lookup x).isNone && !R.contains x && if L.contains x then
      opListInit prog L R P t init || opBlankListDecl t init
    else (t == .int || t == .bool) && init.all fun e =>
      (opExpr prog P e && opListUses prog L R e) || opListPop prog L R P e
  | .refDecl x (.place (.var y)) =>
    R.contains x && !L.contains x && (P.lookup x).isNone && !L.contains y && (P.lookup y).isNone
  | .assign (.var x) e =>
    (P.lookup x).isNone && ((opExpr prog P e && opListUses prog L R e) ||
      !R.contains x && if L.contains x then opListLiteralValue prog L R P e else opListPop prog L R P e)
  | .assign (.index (.var x) i) e =>
    L.contains x && (P.lookup x).isNone && opExpr prog P i && opListUses prog L R i &&
      opExpr prog P e && opListUses prog L R e
  | .print args => args.all fun e => opPrintExpr prog P e && opListUses prog L R e
  | .ifElse c yes no =>
    opExpr prog P c && opListUses prog L R c && opBlock prog L R P yes && opBlock prog L R P no
  | .whileLoop c body => opExpr prog P c && opListUses prog L R c && opBlock prog L R P body
  | _ => false

/-- All the statements of a shared block. -/
def opBlock (prog : Program) (L R : List Name) (P : List (Name × Ty)) : List Stmt → Bool
  | [] => true
  | s :: rest => opStmt prog L R P s && opBlock prog L R P rest
end

/-- A function of the fragment: it takes scalar parameters and struct
parameters, none named like one of its list variables or references,
returns `None`, an `Int` or a `Bool`, has no origin, and its body is in
the fragment's grammar. -/
def opFun (prog : Program) (fd : FunDecl) : Bool :=
  fd.params.all (fun prm => (scalarParam prm || structParam prog prm) &&
      !(listNamesBlock fd.body).contains prm.name && !(refNamesBlock fd.body).contains prm.name) &&
    (fd.result == .noneType || fd.result == .int || fd.result == .bool) && fd.origin.isNone &&
    opBlock prog (listNamesBlock fd.body) (refNamesBlock fd.body) (structParams prog fd) fd.body

/-- A program whose functions are all functions of the fragment, in any
number, beside structs that declare no destructor and that elaboration
leaves as they are. -/
def OpFunctions (prog : Program) : Prop :=
  (∀ sd ∈ prog.structs, declaresDestructor sd = false ∧ elabStruct prog sd = sd) ∧
    ∀ fd ∈ prog.funs, opFun prog fd = true

/-- The initializer of a list declaration has the declared list type and
its elements pass the operand grammar and list-use checks. -/
theorem opListInit_parts {prog : Program} {L R : List Name} {P : List (Name × Ty)} {t : Ty} {init : Option Expr}
    (h : opListInit prog L R P t init = true) :
    ∃ u es, t = .list u ∧ init = some (.list (.list u) es) ∧ (u = .int ∨ u = .bool) ∧
      (∀ e ∈ es, opListUses prog L R e = true) ∧ ∀ e ∈ es, opExpr prog P e = true := by
  match t, init, h with
  | .list u, some (.list (.list u') es), h =>
    simp only [opListInit, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.all_eq_true] at h
    obtain ⟨⟨elem, rfl⟩, args⟩ := h
    exact ⟨_, es, rfl, rfl, elem, fun e mem => (args e mem).2, fun e mem => (args e mem).1⟩

theorem opStmt_decl {prog : Program} {L R : List Name} {P : List (Name × Ty)} {x : Name} {t : Ty}
    {init : Option Expr} (h : opStmt prog L R P (.decl x t init) = true) :
    (P.lookup x).isNone = true ∧
    ((x ∈ L ∧ (opListInit prog L R P t init = true ∨ opBlankListDecl t init = true)) ∨
    (x ∉ L ∧ (t = .int ∨ t = .bool) ∧ ∀ e, init = some e →
      (opExpr prog P e = true ∧ opListUses prog L R e = true) ∨ opListPop prog L R P e = true)) := by
  simp only [opStmt, Bool.and_eq_true] at h
  refine ⟨h.1.1, ?_⟩
  have hl := h.2
  split at hl
  · rename_i named
    exact .inl ⟨by simpa using named, Bool.or_eq_true_iff.mp hl⟩
  · rename_i out
    obtain ⟨ty, expr⟩ := Bool.and_eq_true_iff.mp hl
    refine .inr ⟨by simpa using out, by simpa only [beq_iff_eq] using Bool.or_eq_true_iff.mp ty, ?_⟩
    rintro e rfl
    simpa using expr

/-- A declaration of the fragment declares no reference's name. -/
theorem opStmt_decl_notRef {prog : Program} {L R : List Name} {P : List (Name × Ty)} {x : Name} {t : Ty}
    {init : Option Expr} (h : opStmt prog L R P (.decl x t init) = true) : x ∉ R := by
  simp only [opStmt, Bool.and_eq_true] at h
  simpa using h.1.2

/-- A `ref` binding of the fragment binds a name of the references `R`,
of neither a list variable nor a struct parameter, to a variable that is
neither either. -/
theorem opStmt_refDecl {prog : Program} {L R : List Name} {P : List (Name × Ty)} {x : Name} {e : Expr}
    (h : opStmt prog L R P (.refDecl x e) = true) :
    ∃ y, e = .place (.var y) ∧ x ∈ R ∧ x ∉ L ∧ P.lookup x = none ∧ y ∉ L ∧ P.lookup y = none := by
  match e, h with
  | .place (.var y), h =>
    simp only [opStmt, Bool.and_eq_true] at h
    exact ⟨y, rfl, by simpa using h.1.1.1.1, by simpa using h.1.1.1.2, by simpa using h.1.1.2,
      by simpa using h.1.2, by simpa using h.2⟩

theorem opStmt_expr {prog : Program} {L R : List Name} {P : List (Name × Ty)} {e : Expr}
    (h : opStmt prog L R P (.expr e) = true) :
    (opExpr prog P e = true ∧ opListUses prog L R e = true) ∨ opListMutation prog L R P e = true := by
  simpa only [opStmt, Bool.or_eq_true, Bool.and_eq_true] using h

/-- Every recognized mutation has a known list receiver, a mutation
name, and ordinary scalar arguments that need no temporary borrow. -/
theorem opListPop_args {prog : Program} {L R : List Name} {P : List (Name × Ty)} {e : Expr}
    (h : opListPop prog L R P e = true) :
    ∃ x args, e = .method (.var x) "pop" args ∧ x ∈ L ∧ opArgs prog P args = true := by
  unfold opListPop at h
  split at h
  · rename_i x
    exact ⟨x, [], rfl, List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp h).1, by simp [opArgs]⟩
  · rename_i x i
    simp only [Bool.and_eq_true, List.contains_iff_mem] at h
    exact ⟨x, [i], rfl, h.1.1.1, by simp [opArgs, opArg_of_expr h.1.2]⟩
  · cases h

theorem opListMutation_args {prog : Program} {L R : List Name} {P : List (Name × Ty)} {e : Expr}
    (h : opListMutation prog L R P e = true) :
    ∃ x name args, e = .method (.var x) name args ∧ x ∈ L ∧
      (name = "append" ∨ name = "pop") ∧ opArgs prog P args = true := by
  unfold opListMutation at h
  split at h
  · rename_i x a
    simp only [Bool.and_eq_true, List.contains_iff_mem] at h
    exact ⟨x, "append", [a], rfl, h.1.1.1, .inl rfl, by simp [opArgs, opArg_of_expr h.1.2]⟩
  · obtain ⟨x, args, eq, named, ops⟩ := opListPop_args h
    exact ⟨x, "pop", args, eq, named, .inr rfl, ops⟩

/-- A function of the fragment takes scalar parameters and struct
parameters, none named like one of its list variables, returns no
reference, a `None`, an `Int` or a `Bool`, and has a body in the
fragment's grammar. -/
theorem opFun_parts {prog : Program} {fd : FunDecl} (h : opFun prog fd = true) :
    (∀ prm ∈ fd.params, scalarParam prm = true ∨ structParam prog prm = true) ∧
    (∀ prm ∈ fd.params, prm.name ∉ listNamesBlock fd.body) ∧ fd.origin = none ∧
    (fd.result = .noneType ∨ fd.result = .int ∨ fd.result = .bool) ∧
    opBlock prog (listNamesBlock fd.body) (refNamesBlock fd.body) (structParams prog fd) fd.body = true := by
  simp only [opFun, Bool.and_eq_true, List.all_eq_true, Option.isNone_iff_eq_none,
    Bool.not_eq_true', Bool.or_eq_true, beq_iff_eq] at h
  refine ⟨fun prm mem => (h.1.1.1 prm mem).1.1, fun prm mem inL => ?_, h.1.2, ?_, h.2⟩
  · have out := (h.1.1.1 prm mem).1.2
    simp [inL] at out
  · rcases h.1.1.2 with (r | r) | r <;> simp [r]

/-- No parameter of a function of the fragment is named like one of its
references. -/
theorem opFun_refs {prog : Program} {fd : FunDecl} (h : opFun prog fd = true) :
    ∀ prm ∈ fd.params, prm.name ∉ refNamesBlock fd.body := by
  simp only [opFun, Bool.and_eq_true, List.all_eq_true] at h
  intro prm mem inR
  have out := (h.1.1.1 prm mem).2
  simp [inR] at out

mutual
/-- A statement of the first version of the fragment of list locals whose
calls run no code of a struct is a statement of this fragment with no
struct parameters. -/
theorem opStmt_of_list (prog : Program) (L : List Name) : ∀ s : Stmt, listStmt prog L s = true →
    stmtFree prog s = true → opStmt prog L [] [] s = true
  | .pass, _, _ | .ret none, _, _ => by simp [opStmt]
  | .expr (.call f args), h, free => by
    simp only [listStmt, Bool.and_eq_true] at h
    simp [opStmt, opExpr_of_scalar _ h.1 free, opListUses_of_scalar _ h.1 h.2]
  | .ret (some e), h, free => by
    simp only [listStmt, Bool.and_eq_true] at h
    simp [opStmt, opExpr_of_scalar _ h.1 free, opListUses_of_scalar _ h.1 h.2]
  | .decl x t init, h, free => by
    simp only [listStmt] at h
    simp only [stmtFree] at free
    simp only [opStmt, List.lookup, Option.isNone_none, Bool.true_and, List.contains_nil, Bool.not_false]
    by_cases hx : L.contains x = true
    · simp only [hx, ite_true, Bool.and_eq_true] at h ⊢
      apply Bool.or_eq_true_iff.mpr
      left
      obtain ⟨u, es, rfl, rfl, elem, elems, frees⟩ := listInit_parts h.1
      simp only [opListInit, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.all_eq_true]
      exact ⟨⟨elem, trivial⟩, fun e mem => ⟨opExpr_of_scalar e (elems e mem) (frees e mem),
        opListUses_of_scalar e (elems e mem) (avoids_list (by simpa using h.2) e mem)⟩⟩
    · simp only [hx, Bool.false_eq_true, ite_false, Bool.and_eq_true] at h ⊢
      refine ⟨h.1, ?_⟩
      cases init with
      | none => rfl
      | some e =>
        simp only [Option.all_some, Bool.and_eq_true] at h free ⊢
        exact Bool.or_eq_true_iff.mpr (.inl (Bool.and_eq_true_iff.mpr
          ⟨opExpr_of_scalar e h.2.1 free, opListUses_of_scalar e h.2.1 h.2.2⟩))
  | .assign (.var x) e, h, free => by
    simp only [listStmt, Bool.and_eq_true] at h
    simp [opStmt, opExpr_of_scalar _ h.1 free, opListUses_of_scalar _ h.1 h.2, List.lookup]
  | .print args, h, free => by
    simp only [listStmt, List.all_eq_true, Bool.and_eq_true] at h
    simp only [stmtFree, List.all_eq_true] at free
    simp only [opStmt, List.all_eq_true, Bool.and_eq_true]
    exact fun e mem => ⟨opPrintExpr_iff.mpr (.inl (opExpr_of_scalar e (h e mem).1 (free e mem))),
      opListUses_of_scalar e (h e mem).1 (h e mem).2⟩
  | .ifElse c yes no, h, free => by
    simp only [listStmt, Bool.and_eq_true] at h
    simp only [stmtFree, Bool.and_eq_true] at free
    simp [opStmt, opExpr_of_scalar c h.1.1.1 free.1.1, opListUses_of_scalar _ h.1.1.1 h.1.1.2,
      opBlock_of_list prog L yes h.1.2 free.1.2, opBlock_of_list prog L no h.2 free.2]
  | .whileLoop c body, h, free => by
    simp only [listStmt, Bool.and_eq_true] at h
    simp only [stmtFree, Bool.and_eq_true] at free
    simp [opStmt, opExpr_of_scalar c h.1.1 free.1, opListUses_of_scalar _ h.1.1 h.1.2,
      opBlock_of_list prog L body h.2 free.2]
  | .expr (.int _), h, _ | .expr (.bool _), h, _ | .expr (.str _), h, _ | .expr (.place _), h, _
  | .expr (.transfer _), h, _ | .expr (.copy _), h, _ | .expr (.method ..), h, _
  | .expr (.unary ..), h, _ | .expr (.binary ..), h, _ | .expr (.list ..), h, _
  | .expr (.listInit ..), h, _ | .expr (.withDrops ..), h, _ | .expr (.temp ..), h, _
  | .assign (.field ..) _, h, _ | .assign (.index ..) _, h, _ | .assign (.transferred _) _, h, _
  | .refDecl .., h, _ | .discard _, h, _ | .drop _, h, _ | .dropIfPresent _, h, _ => by
    simp [listStmt] at h

/-- A block of the first version of the fragment of list locals whose
calls run no code of a struct is a block of this fragment with no struct
parameters. -/
theorem opBlock_of_list (prog : Program) (L : List Name) : ∀ b : List Stmt, listBlock prog L b = true →
    blockFree prog b = true → opBlock prog L [] [] b = true
  | [], _, _ => by simp [opBlock]
  | s :: rest, h, free => by
    simp only [listBlock, Bool.and_eq_true] at h
    simp only [blockFree, Bool.and_eq_true] at free
    simp [opBlock, opStmt_of_list prog L s h.1 free.1, opBlock_of_list prog L rest h.2 free.2]
end


mutual
/-- A statement of the grammar with no reference names binds no
reference. -/
theorem refNames_of_op (prog : Program) (L : List Name) (P : List (Name × Ty)) :
    ∀ s : Stmt, opStmt prog L [] P s = true → refNames s = []
  | .ifElse c yes no, h => by
    simp only [opStmt, Bool.and_eq_true] at h
    simp [refNames, refNamesBlock_of_op prog L P yes h.1.2, refNamesBlock_of_op prog L P no h.2]
  | .whileLoop c body, h => by
    simp only [opStmt, Bool.and_eq_true] at h
    simp [refNames, refNamesBlock_of_op prog L P body h.2]
  | .refDecl _ e, h => by
    obtain ⟨-, -, named, -⟩ := opStmt_refDecl h
    cases named
  | .pass, _ | .ret _, _ | .expr _, _ | .decl .., _ | .assign .., _ | .print _, _ | .discard _, _
  | .drop _, _ | .dropIfPresent _, _ => rfl

/-- A block of the grammar with no reference names binds no reference. -/
theorem refNamesBlock_of_op (prog : Program) (L : List Name) (P : List (Name × Ty)) :
    ∀ b : List Stmt, opBlock prog L [] P b = true → refNamesBlock b = []
  | [], _ => rfl
  | s :: rest, h => by
    simp only [opBlock, Bool.and_eq_true] at h
    simp [refNamesBlock, refNames_of_op prog L P s h.1, refNamesBlock_of_op prog L P rest h.2]
end

/-- A program of the first version of the fragment of list locals is a
program of this fragment. -/
theorem ListFunctions.v1.ops {prog : Program} (h : ListFunctions.v1 prog) : OpFunctions prog := by
  refine ⟨h.1, fun fd mem => ?_⟩
  obtain ⟨list, free⟩ := h.2 fd mem
  obtain ⟨params, out, origin, body⟩ := listFun_parts list
  have none := structParams_scalar (prog := prog) params
  have result : fd.result = .noneType ∨ fd.result = .int ∨ fd.result = .bool := by
    simp only [listFun, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at list
    rcases list.1.1.2 with (r | r) | r <;> simp [r]
  have ops := opBlock_of_list prog _ _ body free
  have refs := refNamesBlock_of_op prog _ _ _ ops
  simp only [opFun, none, refs, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq,
    Option.isNone_iff_eq_none, Bool.not_eq_true']
  refine ⟨⟨⟨fun prm mem => ⟨⟨.inl (params prm mem), ?_⟩, by simp⟩, ?_⟩, origin⟩, ops⟩
  · simpa using out prm mem
  · rcases result with r | r | r <;> simp [r]

end MojoGrimoire.Soundness
