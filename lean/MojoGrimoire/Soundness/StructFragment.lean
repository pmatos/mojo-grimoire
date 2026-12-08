import MojoGrimoire.Soundness.ListFragment

/-!
The fragment of functions with `read` struct parameters. Its programs are
those of the fragment of list locals, with three more forms:

- a function may take `read` parameters of a struct type of the program
  that is not used by value (`structParam`);
- a read of an `Int` or a `Bool` field of such a parameter, `p.f` or
  `p.f.g`, may stand wherever a scalar operand goes (`fieldRead`);
- a construction `S(args)` of a struct that is `@fieldwise_init`,
  declares no `__init__`, is not used by value and has fields of type
  `Int`, `Bool` or a struct (`constructs`), may be an argument of a call or
  of another construction.

A struct parameter is named only as the variable of a field read: no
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

/-- Whether a call of `f` constructs a struct of the fragment: a struct of
the program, `@fieldwise_init`, with no `__init__`, not used by value,
whose fields are `Int`s, `Bool`s or structs, and whose name names no
method and is not `len`, so that no construction takes a list. -/
def constructs (prog : Program) (f : Name) : Bool :=
  f != "len" && (calleeMethod f).isNone && (findStruct prog f).any fun sd =>
    sd.fieldwiseInit && sd.init.isNone && !sd.registerPassable &&
      sd.fields.all fun d => d.2 == .int || d.2 == .bool || d.2 matches .struct _

/-- A `read` parameter of a struct type of the program that is not used by
value. -/
def structParam (prog : Program) (prm : Param) : Bool :=
  prm.conv == .read && match prm.ty with
    | .struct s => (findStruct prog s).any (!·.registerPassable)
    | _ => false

/-- The `read` struct parameters of the function `fd`, each with its type. -/
def structParams (prog : Program) (fd : FunDecl) : List (Name × Ty) :=
  (fd.params.filter (structParam prog)).map fun prm => (prm.name, prm.ty)

/-- The variable that a place of fields starts from. -/
def placeRoot : Place → Option Name
  | .var x => some x
  | .field q _ => placeRoot q
  | _ => none

/-- The type of the place of fields `p` whose variable has the type `t`:
each field is one that the struct of the type before it declares. -/
def pathTy (prog : Program) (t : Ty) : Place → Option Ty
  | .var _ => some t
  | .field q f => match pathTy prog t q with
    | some (.struct s) => (findStruct prog s).bind (fieldTy · f)
    | _ => none
  | _ => none

/-- Whether the place `p` reads an `Int` or a `Bool` field of one of the
struct parameters `P`, through any number of fields. -/
def fieldRead (prog : Program) (P : List (Name × Ty)) : Place → Bool
  | p@(.field ..) => match placeRoot p with
    | some x => match P.lookup x with
      | some t => (pathTy prog t p).any fun u => u == .int || u == .bool
      | none => false
    | none => false
  | _ => false

mutual
/-- The expressions of the fragment in a function whose struct parameters
are `P`, where a scalar value goes: a literal, a variable that is no
struct parameter, a field read, a call of a function of the program, or of
the standard library's `len`, with arguments of the fragment, or an
operator on expressions of the fragment. -/
def opExpr (prog : Program) (P : List (Name × Ty)) : Expr → Bool
  | .int _ | .bool _ => true
  | .place (.var x) => (P.lookup x).isNone
  | .place p => fieldRead prog P p
  | .call f args => (P.lookup f).isNone && structFree prog f && opArgs prog P args
  | .unary _ a => opExpr prog P a
  | .binary _ a b => opExpr prog P a && opExpr prog P b
  | _ => false

/-- An argument of a call or of a construction: an expression of the
fragment, or a construction of a struct of the fragment whose arguments
are arguments of the fragment. -/
def opArg (prog : Program) (P : List (Name × Ty)) : Expr → Bool
  | .call f args =>
    if constructs prog f then (P.lookup f).isNone && opArgs prog P args
    else opExpr prog P (.call f args)
  | e => opExpr prog P e

/-- The arguments of a call or of a construction. -/
def opArgs (prog : Program) (P : List (Name × Ty)) : List Expr → Bool
  | [] => true
  | a :: rest => opArg prog P a && opArgs prog P rest
end

/-- An argument of the fragment is no transfer `q^`. -/
theorem opArg_not_transfer {prog : Program} {P : List (Name × Ty)} {a : Expr}
    (h : opArg prog P a = true) : ∀ p, a ≠ .transfer p := by
  intro p heq
  subst heq
  simp [opArg, opExpr] at h

/-- The elements of a list literal that initializes a variable. -/
def initElems : Option Expr → List Expr
  | some (.list _ es) => es
  | _ => []

mutual
/-- The statements of the fragment, in a function of the program `prog`
whose list variables are `L` and whose struct parameters are `P`: those
of the fragment of list locals, with expressions of this fragment, none
of which names a list variable but as the argument of `len`, and no
declaration or assignment of a variable named like a struct parameter. -/
def opStmt (prog : Program) (L : List Name) (P : List (Name × Ty)) : Stmt → Bool
  | .pass => true
  | .expr (.call f args) => opExpr prog P (.call f args) && avoids prog L (.call f args)
  | .ret none => true
  | .ret (some e) => opExpr prog P e && avoids prog L e
  | .decl x t init =>
    (P.lookup x).isNone && if L.contains x then
      listInit prog t init && init.all (avoids prog L) && (initElems init).all (opExpr prog P)
    else (t == .int || t == .bool) && init.all fun e => opExpr prog P e && avoids prog L e
  | .assign (.var x) e => (P.lookup x).isNone && opExpr prog P e && avoids prog L e
  | .print args => args.all fun e => opExpr prog P e && avoids prog L e
  | .ifElse c yes no =>
    opExpr prog P c && avoids prog L c && opBlock prog L P yes && opBlock prog L P no
  | .whileLoop c body => opExpr prog P c && avoids prog L c && opBlock prog L P body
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

/-- The arguments are in the fragment when each one is. -/
theorem opArgs_eq_all (prog : Program) (P : List (Name × Ty)) (args : List Expr) :
    opArgs prog P args = args.all (opArg prog P) := by
  induction args with
  | nil => simp [opArgs]
  | cons a rest ih => simp [opArgs, ih]

/-- A function of the program that runs no code of a struct is no
construction. -/
theorem constructs_free {prog : Program} {f : Name} (free : structFree prog f = true) :
    constructs prog f = false := by
  have none : findStruct prog f = none := by simpa [structFree] using (Bool.and_eq_true_iff.mp free).1
  simp [constructs, none]

/-- An expression of the fragment is an argument of it. -/
theorem opArg_of_expr {prog : Program} {P : List (Name × Ty)} {e : Expr}
    (h : opExpr prog P e = true) : opArg prog P e = true := by
  cases e with
  | call f args =>
    have free : structFree prog f = true := by simp only [opExpr, Bool.and_eq_true] at h; exact h.1.2
    simp [opArg, constructs_free free, h]
  | _ => simpa [opArg] using h

mutual
/-- A scalar expression whose calls run no code of a struct is an
expression of the fragment in a function with no struct parameters. -/
theorem opExpr_of_scalar {prog : Program} : (e : Expr) → scalarExpr e = true →
    callsFree prog e = true → opExpr prog [] e = true
  | .int _, _, _ | .bool _, _, _ | .place (.var _), _, _ => by simp [opExpr]
  | .call f args, scalar, free => by
    simp only [callsFree, Bool.and_eq_true] at free
    simp [opExpr, free.1, List.lookup, opArgs_of_scalar args (scalarCall_args scalar) free.2]
  | .unary _ a, scalar, free => by simpa [opExpr] using opExpr_of_scalar a scalar free
  | .binary _ a b, scalar, free => by
    simp only [scalarExpr, Bool.and_eq_true] at scalar
    simp only [callsFree, Bool.and_eq_true] at free
    simp [opExpr, opExpr_of_scalar a scalar.1 free.1, opExpr_of_scalar b scalar.2 free.2]
  | .place (.field ..), scalar, _ | .place (.index ..), scalar, _
  | .place (.transferred _), scalar, _ | .str _, scalar, _ | .transfer _, scalar, _
  | .copy _, scalar, _ | .method .., scalar, _ | .list .., scalar, _
  | .listInit .., scalar, _ | .withDrops .., scalar, _ | .temp .., scalar, _ => by
    simp [scalarExpr] at scalar

/-- Scalar arguments whose calls run no code of a struct are arguments of
the fragment in a function with no struct parameters. -/
theorem opArgs_of_scalar {prog : Program} : (args : List Expr) → scalarArgs args = true →
    callsFreeArgs prog args = true → opArgs prog [] args = true
  | [], _, _ => by simp [opArgs]
  | a :: rest, scalar, free => by
    simp only [scalarArgs, Bool.and_eq_true] at scalar
    simp only [callsFreeArgs, Bool.and_eq_true] at free
    simp [opArgs, opArg_of_expr (opExpr_of_scalar a scalar.1 free.1),
      opArgs_of_scalar rest scalar.2 free.2]
end

/-- An expression statement of the fragment is a call of a function that
avoids the list variables. -/
theorem opStmt_expr {prog : Program} {L : List Name} {P : List (Name × Ty)} {e : Expr}
    (h : opStmt prog L P (.expr e) = true) :
    ∃ f args, e = .call f args ∧ opExpr prog P (.call f args) = true ∧ avoids prog L (.call f args) = true := by
  cases e with
  | call f args =>
    simp only [opStmt, Bool.and_eq_true] at h
    exact ⟨f, args, rfl, h.1, h.2⟩
  | _ => simp [opStmt] at h

/-- A declaration of the fragment declares no struct parameter's name, and
is a list declaration, of a list variable, or a scalar declaration whose
initializer, if any, is an expression of the fragment. -/
theorem opStmt_decl {prog : Program} {L : List Name} {P : List (Name × Ty)} {x : Name} {t : Ty}
    {init : Option Expr} (h : opStmt prog L P (.decl x t init) = true) :
    (P.lookup x).isNone = true ∧ ((x ∈ L ∧ ∃ u es, t = .list u ∧ init = some (.list (.list u) es) ∧
      (u = .int ∨ u = .bool) ∧ (∀ e ∈ es, scalarExpr e = true) ∧ (∀ e ∈ es, callsFree prog e = true) ∧
      (∀ e ∈ es, avoids prog L e = true) ∧ ∀ e ∈ es, opExpr prog P e = true) ∨
    (x ∉ L ∧ (t = .int ∨ t = .bool) ∧ ∀ e, init = some e → opExpr prog P e = true ∧ avoids prog L e = true)) := by
  simp only [opStmt, Bool.and_eq_true] at h
  refine ⟨h.1, ?_⟩
  have hl := h.2
  split at hl
  · rename_i named
    obtain ⟨⟨shape, avoid⟩, fields⟩ := Bool.and_eq_true_iff.mp hl |>.imp_left Bool.and_eq_true_iff.mp
    obtain ⟨u, es, rfl, rfl, elem, elems, free⟩ := listInit_parts shape
    exact .inl ⟨by simpa using named, u, es, rfl, rfl, elem, elems, free, avoids_list (by simpa using avoid),
      by simpa [initElems] using fields⟩
  · rename_i out
    obtain ⟨ty, expr⟩ := Bool.and_eq_true_iff.mp hl
    refine .inr ⟨by simpa using out, by simpa only [beq_iff_eq] using Bool.or_eq_true_iff.mp ty, ?_⟩
    rintro e rfl
    simpa using expr

/-- A construction of the fragment names no method. -/
theorem calleeMethod_constructs {prog : Program} {f : Name} (h : constructs prog f = true) :
    calleeMethod f = none := by
  simp only [constructs, Bool.and_eq_true, Option.isNone_iff_eq_none] at h
  exact h.1.2

/-- No construction of the fragment is named `len`. -/
theorem constructs_len {prog : Program} {f : Name} (h : constructs prog f = true) : f ≠ "len" := by
  simp only [constructs, Bool.and_eq_true, bne_iff_ne] at h
  exact h.1.1

/-- A struct parameter has a struct type. -/
theorem structParam_ty {prog : Program} {prm : Param} (h : structParam prog prm = true) :
    ∃ S, prm.ty = .struct S := by
  simp only [structParam, Bool.and_eq_true] at h
  have ty := h.2
  split at ty
  · exact ⟨_, ‹_›⟩
  · cases ty

/-- A scalar parameter is no struct parameter. -/
theorem structParam_scalar {prog : Program} {prm : Param} (h : scalarParam prm = true) :
    structParam prog prm = false := by
  obtain ⟨-, ty⟩ := scalarParam_parts h
  rcases ty with t | t <;> simp [structParam, t]

/-- A function with scalar parameters has no struct parameters. -/
theorem structParams_scalar {prog : Program} {fd : FunDecl} (h : ∀ prm ∈ fd.params, scalarParam prm = true) :
    structParams prog fd = [] := by
  simp only [structParams, List.map_eq_nil_iff, List.filter_eq_nil_iff]
  intro prm mem
  simp [structParam_scalar (h prm mem)]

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
    simp [opStmt, opExpr_of_scalar _ h.1 free, h.2]
  | .ret (some e), h, free => by
    simp only [listStmt, Bool.and_eq_true] at h
    simp [opStmt, opExpr_of_scalar _ h.1 free, h.2]
  | .decl x t init, h, free => by
    simp only [listStmt] at h
    simp only [stmtFree] at free
    simp only [opStmt, List.lookup, Option.isNone_none, Bool.true_and]
    by_cases hx : L.contains x = true
    · simp only [hx, ite_true, Bool.and_eq_true] at h ⊢
      refine ⟨h, ?_⟩
      obtain ⟨u, es, rfl, rfl, -, elems, frees⟩ := listInit_parts h.1
      simp only [initElems, List.all_eq_true]
      exact fun e mem => opExpr_of_scalar e (elems e mem) (frees e mem)
    · simp only [hx, Bool.false_eq_true, ite_false, Bool.and_eq_true] at h ⊢
      refine ⟨h.1, ?_⟩
      cases init with
      | none => rfl
      | some e =>
        simp only [Option.all_some, Bool.and_eq_true] at h free ⊢
        exact ⟨opExpr_of_scalar e h.2.1 free, h.2.2⟩
  | .assign (.var x) e, h, free => by
    simp only [listStmt, Bool.and_eq_true] at h
    simp [opStmt, opExpr_of_scalar _ h.1 free, h.2, List.lookup]
  | .print args, h, free => by
    simp only [listStmt, List.all_eq_true, Bool.and_eq_true] at h
    simp only [stmtFree, List.all_eq_true] at free
    simp only [opStmt, List.all_eq_true, Bool.and_eq_true]
    exact fun e mem => ⟨opExpr_of_scalar e (h e mem).1 (free e mem), (h e mem).2⟩
  | .ifElse c yes no, h, free => by
    simp only [listStmt, Bool.and_eq_true] at h
    simp only [stmtFree, Bool.and_eq_true] at free
    simp [opStmt, opExpr_of_scalar c h.1.1.1 free.1.1, h.1.1.2,
      opBlock_of_list prog L yes h.1.2 free.1.2, opBlock_of_list prog L no h.2 free.2]
  | .whileLoop c body, h, free => by
    simp only [listStmt, Bool.and_eq_true] at h
    simp only [stmtFree, Bool.and_eq_true] at free
    simp [opStmt, opExpr_of_scalar c h.1.1 free.1, h.1.2,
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
