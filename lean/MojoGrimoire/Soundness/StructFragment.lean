import MojoGrimoire.Soundness.StructOperands

/-!
The fragment of functions with `read` struct parameters. Its programs are
those of the fragment of list locals, with four more forms:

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
  of a `mut` parameter (`opListUses`).

A scalar expression may be evaluated on a line of its own. A struct
parameter is named only as the variable of a field read: no
expression uses it as a variable, no call names it, and no statement
declares or assigns a variable of its name.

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
def opListInit (prog : Program) (L : List Name) (P : List (Name × Ty)) : Ty → Option Expr → Bool
  | .list u, some (.list (.list u') es) =>
    (u == .int || u == .bool) && u' == u && es.all fun e => opExpr prog P e && opListUses prog L e
  | _, _ => false

mutual
/-- The statements of the fragment, in a function of the program `prog`
whose list variables are `L` and whose struct parameters are `P`. The
expressions may use list variables as the base of an element read or as
the argument of `len`. A declaration or assignment cannot bind a name
of a struct parameter. -/
def opStmt (prog : Program) (L : List Name) (P : List (Name × Ty)) : Stmt → Bool
  | .pass => true
  | .expr e => opExpr prog P e && opListUses prog L e
  | .ret none => true
  | .ret (some e) => opExpr prog P e && opListUses prog L e
  | .decl x t init =>
    (P.lookup x).isNone && if L.contains x then
      opListInit prog L P t init
    else (t == .int || t == .bool) && init.all fun e => opExpr prog P e && opListUses prog L e
  | .assign (.var x) e => (P.lookup x).isNone && opExpr prog P e && opListUses prog L e
  | .print args => args.all fun e => opExpr prog P e && opListUses prog L e
  | .ifElse c yes no =>
    opExpr prog P c && opListUses prog L c && opBlock prog L P yes && opBlock prog L P no
  | .whileLoop c body => opExpr prog P c && opListUses prog L c && opBlock prog L P body
  | _ => false

/-- A block of statements of the fragment. -/
def opBlock (prog : Program) (L : List Name) (P : List (Name × Ty)) : List Stmt → Bool
  | [] => true
  | s :: rest => opStmt prog L P s && opBlock prog L P rest
end

/-- A function of the fragment: it takes scalar parameters and struct
parameters, none named like one of its list variables, returns `None`,
an `Int` or a `Bool`, has no origin, and its body is in the fragment's
grammar. -/
def opFun (prog : Program) (fd : FunDecl) : Bool :=
  fd.params.all (fun prm => (scalarParam prm || structParam prog prm) &&
      !(listNamesBlock fd.body).contains prm.name) &&
    (fd.result == .noneType || fd.result == .int || fd.result == .bool) && fd.origin.isNone &&
    opBlock prog (listNamesBlock fd.body) (structParams prog fd) fd.body

/-- A program whose functions are all functions of the fragment, in any
number, beside structs that declare no destructor and that elaboration
leaves as they are. -/
def OpFunctions (prog : Program) : Prop :=
  (∀ sd ∈ prog.structs, declaresDestructor sd = false ∧ elabStruct prog sd = sd) ∧
    ∀ fd ∈ prog.funs, opFun prog fd = true

/-- A statement may evaluate an expression of the fragment that uses its
function's list variables only where the grammar allows them. -/
theorem opStmt_expr {prog : Program} {L : List Name} {P : List (Name × Ty)} {e : Expr}
    (h : opStmt prog L P (.expr e) = true) :
    opExpr prog P e = true ∧ opListUses prog L e = true :=
  Bool.and_eq_true_iff.mp h

/-- The initializer of a list declaration has the declared list type and
its elements pass the operand grammar and list-use checks. -/
theorem opListInit_parts {prog : Program} {L : List Name} {P : List (Name × Ty)} {t : Ty} {init : Option Expr}
    (h : opListInit prog L P t init = true) :
    ∃ u es, t = .list u ∧ init = some (.list (.list u) es) ∧ (u = .int ∨ u = .bool) ∧
      (∀ e ∈ es, opListUses prog L e = true) ∧ ∀ e ∈ es, opExpr prog P e = true := by
  match t, init, h with
  | .list u, some (.list (.list u') es), h =>
    simp only [opListInit, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.all_eq_true] at h
    obtain ⟨⟨elem, rfl⟩, args⟩ := h
    exact ⟨_, es, rfl, rfl, elem, fun e mem => (args e mem).2, fun e mem => (args e mem).1⟩

/-- A declaration of the fragment declares no struct parameter's name, and
is a list declaration, of a list variable, or a scalar declaration whose
initializer, if any, is an expression of the fragment. -/
theorem opStmt_decl {prog : Program} {L : List Name} {P : List (Name × Ty)} {x : Name} {t : Ty}
    {init : Option Expr} (h : opStmt prog L P (.decl x t init) = true) :
    (P.lookup x).isNone = true ∧ ((x ∈ L ∧ ∃ u es, t = .list u ∧ init = some (.list (.list u) es) ∧
      (u = .int ∨ u = .bool) ∧
      (∀ e ∈ es, opListUses prog L e = true) ∧ ∀ e ∈ es, opExpr prog P e = true) ∨
    (x ∉ L ∧ (t = .int ∨ t = .bool) ∧ ∀ e, init = some e → opExpr prog P e = true ∧ opListUses prog L e = true)) := by
  simp only [opStmt, Bool.and_eq_true] at h
  refine ⟨h.1, ?_⟩
  have hl := h.2
  split at hl
  · rename_i named
    exact .inl ⟨by simpa using named, opListInit_parts hl⟩
  · rename_i out
    obtain ⟨ty, expr⟩ := Bool.and_eq_true_iff.mp hl
    refine .inr ⟨by simpa using out, by simpa only [beq_iff_eq] using Bool.or_eq_true_iff.mp ty, ?_⟩
    rintro e rfl
    simpa using expr

/-- A function of the fragment takes scalar parameters and struct
parameters, none named like one of its list variables, returns no
reference, a `None`, an `Int` or a `Bool`, and has a body in the
fragment's grammar. -/
theorem opFun_parts {prog : Program} {fd : FunDecl} (h : opFun prog fd = true) :
    (∀ prm ∈ fd.params, scalarParam prm = true ∨ structParam prog prm = true) ∧
    (∀ prm ∈ fd.params, prm.name ∉ listNamesBlock fd.body) ∧ fd.origin = none ∧
    (fd.result = .noneType ∨ fd.result = .int ∨ fd.result = .bool) ∧
    opBlock prog (listNamesBlock fd.body) (structParams prog fd) fd.body = true := by
  simp only [opFun, Bool.and_eq_true, List.all_eq_true, Option.isNone_iff_eq_none,
    Bool.not_eq_true', Bool.or_eq_true, beq_iff_eq] at h
  refine ⟨fun prm mem => (h.1.1.1 prm mem).1, fun prm mem inL => ?_, h.1.2, ?_, h.2⟩
  · have out := (h.1.1.1 prm mem).2
    simp [inL] at out
  · rcases h.1.1.2 with (r | r) | r <;> simp [r]

mutual
/-- A statement of the fragment of list locals whose calls run no code of
a struct is a statement of this fragment with no struct parameters. -/
theorem opStmt_of_list (prog : Program) (L : List Name) : ∀ s : Stmt, listStmt prog L s = true →
    stmtFree prog s = true → opStmt prog L [] s = true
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
    simp only [opStmt, List.lookup, Option.isNone_none, Bool.true_and]
    by_cases hx : L.contains x = true
    · simp only [hx, ite_true, Bool.and_eq_true] at h ⊢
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
        exact ⟨opExpr_of_scalar e h.2.1 free, opListUses_of_scalar e h.2.1 h.2.2⟩
  | .assign (.var x) e, h, free => by
    simp only [listStmt, Bool.and_eq_true] at h
    simp [opStmt, opExpr_of_scalar _ h.1 free, opListUses_of_scalar _ h.1 h.2, List.lookup]
  | .print args, h, free => by
    simp only [listStmt, List.all_eq_true, Bool.and_eq_true] at h
    simp only [stmtFree, List.all_eq_true] at free
    simp only [opStmt, List.all_eq_true, Bool.and_eq_true]
    exact fun e mem => ⟨opExpr_of_scalar e (h e mem).1 (free e mem), opListUses_of_scalar e (h e mem).1 (h e mem).2⟩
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

/-- A block of the fragment of list locals whose calls run no code of a
struct is a block of this fragment with no struct parameters. -/
theorem opBlock_of_list (prog : Program) (L : List Name) : ∀ b : List Stmt, listBlock prog L b = true →
    blockFree prog b = true → opBlock prog L [] b = true
  | [], _, _ => by simp [opBlock]
  | s :: rest, h, free => by
    simp only [listBlock, Bool.and_eq_true] at h
    simp only [blockFree, Bool.and_eq_true] at free
    simp [opBlock, opStmt_of_list prog L s h.1 free.1, opBlock_of_list prog L rest h.2 free.2]
end

/-- A program of the fragment of list locals is a program of this
fragment. -/
theorem ListFunctions.ops {prog : Program} (h : ListFunctions prog) : OpFunctions prog := by
  refine ⟨h.1, fun fd mem => ?_⟩
  obtain ⟨list, free⟩ := h.2 fd mem
  obtain ⟨params, out, origin, body⟩ := listFun_parts list
  have none := structParams_scalar (prog := prog) params
  have result : fd.result = .noneType ∨ fd.result = .int ∨ fd.result = .bool := by
    simp only [listFun, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at list
    rcases list.1.1.2 with (r | r) | r <;> simp [r]
  simp only [opFun, none, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq,
    Option.isNone_iff_eq_none, Bool.not_eq_true']
  refine ⟨⟨⟨fun prm mem => ⟨.inl (params prm mem), ?_⟩, ?_⟩, origin⟩,
    opBlock_of_list prog _ _ body free⟩
  · simpa using out prm mem
  · rcases result with r | r | r <;> simp [r]

end MojoGrimoire.Soundness
