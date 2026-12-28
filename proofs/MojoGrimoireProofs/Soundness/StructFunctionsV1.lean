import MojoGrimoireProofs.Soundness.StructInitializerV1

/-!
The first widening of `StructFunctions`. Calls may forward struct borrows
or use constructors with explicit initializers. This grammar retains the
original restrictions on scalar statements and list literals. Neither
inclusion depends on a program passing validation.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Elab

namespace StructFunctions.v1

/-- Fieldwise initialization or an explicit initializer of the fragment. -/
def constructorCall (prog : Program) (f : Name) : Bool :=
  f != "len" && (calleeMethod f).isNone && (findStruct prog f).any fun sd =>
    !sd.registerPassable && match sd.init with
    | none => sd.fieldwiseInit &&
        sd.fields.all fun d => d.2 == .int || d.2 == .bool || (d.2 matches .struct _)
    | some fd => eligible prog sd fd

/-- A constructor supplies the receiver. Its arguments correspond to the
remaining parameters. Fieldwise initialization takes no borrows. -/
def parameters (prog : Program) (f : Name) : List Param :=
  match findStruct prog f with
  | some sd => (sd.init.map (·.params.tail)).getD []
  | none => ((findCallee prog f).map (·.params)).getD []

mutual
/-- A scalar expression may call an ordinary function with borrowed
struct arguments or new struct values. -/
def expr (prog : Program) (P : List (Name × Ty)) : Expr → Bool
  | .int _ | .bool _ => true
  | .place (.var x) => (P.lookup x).isNone
  | .place p => readsField prog P p
  | .call f args => (P.lookup f).isNone && structFree prog f && arguments prog P args (parameters prog f)
  | .unary _ a => expr prog P a
  | .binary _ a b => expr prog P a && expr prog P b
  | _ => false

/-- A scalar or a construction. Only a read-only struct parameter can
also receive an existing struct borrow. -/
def argument (prog : Program) (P : List (Name × Ty)) : Expr → Bool
  | .call f args =>
    (P.lookup f).isNone && (structFree prog f || constructorCall prog f) &&
      arguments prog P args (parameters prog f)
  | e => expr prog P e

/-- Match each forwarded borrow against its own parameter position. -/
def arguments (prog : Program) (P : List (Name × Ty)) : List Expr → List Param → Bool
  | [], _ => true
  | a :: rest, params => (argument prog P a || (params.head?.any (structParam prog) && borrow prog P a)) &&
      arguments prog P rest params.tail
end

mutual
/-- The statements of the fragment, in a function of the program `prog`
whose list variables are `L` and whose struct parameters are `P`: those
of the first version of the fragment of list locals, `ListFunctions.v1`,
with expressions of this fragment, none of which names a list variable
but as the argument of `len`, and no declaration or assignment of a
variable named like a struct parameter.
List literal elements retain the grammar of the list-local fragment. -/
def stmt (prog : Program) (L : List Name) (P : List (Name × Ty)) : Stmt → Bool
  | .pass => true
  | .expr (.call f args) => expr prog P (.call f args) && avoids prog L (.call f args)
  | .ret none => true
  | .ret (some e) => expr prog P e && avoids prog L e
  | .decl x t init =>
    (P.lookup x).isNone && if L.contains x then
      listInit prog t init && init.all (avoids prog L) && (listLiteralElems init).all (expr prog P)
    else (t == .int || t == .bool) && init.all fun e => expr prog P e && avoids prog L e
  | .assign (.var x) e => (P.lookup x).isNone && expr prog P e && avoids prog L e
  | .print args => args.all fun e => expr prog P e && avoids prog L e
  | .ifElse c yes no =>
    expr prog P c && avoids prog L c && block prog L P yes && block prog L P no
  | .whileLoop c body => expr prog P c && avoids prog L c && block prog L P body
  | _ => false

/-- A block of statements of the fragment. -/
def block (prog : Program) (L : List Name) (P : List (Name × Ty)) : List Stmt → Bool
  | [] => true
  | s :: rest => stmt prog L P s && block prog L P rest
end

/-- A function of the fragment: it takes scalar parameters and struct
parameters, none named like one of its list variables, returns `None`,
an `Int` or a `Bool`, has no origin, and its body is in the fragment's
grammar. -/
def function (prog : Program) (fd : FunDecl) : Bool :=
  let lists := listNamesBlock fd.body
  fd.params.all (fun prm => (scalarParam prm || structParam prog prm) && !lists.contains prm.name) &&
    (fd.result == .noneType || fd.result == .int || fd.result == .bool) && fd.origin.isNone &&
    block prog lists (structParams prog fd) fd.body

end StructFunctions.v1

/-- A program of functions that admit read-only struct parameters, beside
struct declarations with no destructor that elaborate to themselves. -/
def StructFunctions.v1 (prog : Program) : Prop :=
  (∀ sd ∈ prog.structs, declaresDestructor sd = false ∧ elabStruct prog sd = sd) ∧
    ∀ fd ∈ prog.funs, StructFunctions.v1.function prog fd = true

/-- Functions that can forward read-only struct borrows and construct
struct arguments with explicit initializers. -/
def StructFunctions : Program → Prop := StructFunctions.v1

namespace StructFunctions.v1

theorem constructorCall_of_fieldwise {prog f} (h : construction prog f = true) :
    constructorCall prog f = true := by
  simp only [construction, Bool.and_eq_true, Option.any_eq_true, Option.isNone_iff_eq_none] at h
  obtain ⟨⟨len, method⟩, sd, found, ⟨⟨⟨field, init⟩, reg⟩, tys⟩⟩ := h
  simp only [constructorCall, found, len, method, init, reg, field, Option.any_some, Bool.true_and]
  exact tys

theorem constructorCall_ops {prog f} (shape : SourceShape prog) (source : sourceCallee prog f = true)
    (h : constructorCall prog f = true) : constructs prog f = true := by
  simp only [constructorCall, Bool.and_eq_true, Option.any_eq_true] at h
  obtain ⟨-, sd, found, -, init⟩ := h
  cases eq : sd.init with
  | none =>
    simp only [eq, Bool.and_eq_true] at init
    exact constructs_fieldwise shape.plain shape.members source found eq init.1 init.2
  | some fd =>
    simp only [eq] at init
    have ordinary := sourceCallee_ordinary source
    have first : prog.structs.find? (·.name == f) = some sd := (shape.plain.declares found ordinary.unheld).first
    have eligible := eligible_ops shape (List.mem_of_find?_eq_some first) eq init
    simp only [sourceCallee, found, Bool.and_eq_true] at source
    obtain ⟨-, ⟨⟨len, reg⟩, print⟩, own⟩ := source
    simp only [constructs, len, ordinary.named, ordinary.noMethod, first, reg, print, own, eq, eligible,
      Option.isNone_none, Option.any_some, Bool.and_self]

theorem argument_of_expr {prog P e} (h : expr prog P e = true) : argument prog P e = true := by
  cases e <;> simp only [expr, argument, Bool.and_eq_true, Bool.or_eq_true] at * <;> grind

mutual
theorem expr_of_field (prog : Program) (P : List (Name × Ty)) :
    (e : Expr) → fieldExpr prog P e = true → expr prog P e = true
  | .call f args, h => by
    simp only [fieldExpr, Bool.and_eq_true] at h
    simp only [expr, Bool.and_eq_true]
    exact ⟨h.1, arguments_of_field prog P args h.2 _⟩
  | .unary _ a, h => by simpa only [expr] using expr_of_field prog P a (by simpa only [fieldExpr] using h)
  | .binary _ a b, h => by
    simp only [fieldExpr, Bool.and_eq_true] at h
    simp [expr, expr_of_field prog P a h.1, expr_of_field prog P b h.2]
  | .int _, _ | .bool _, _ => by simp [expr]
  | .place (.var _), h | .place (.field ..), h | .place (.index ..), h | .place (.transferred _), h
  | .place (.deref ..), h | .num _, h | .funRef _, h | .callValue .., h
  | .str _, h | .transfer _, h | .copy _, h | .method .., h
  | .list .., h | .listInit .., h | .withDrops .., h | .temp .., h => by simpa only [fieldExpr, expr] using h

theorem argument_of_field (prog : Program) (P : List (Name × Ty)) :
    (e : Expr) → fieldArg prog P e = true → argument prog P e = true
  | .call f args, h => by
    simp only [fieldArg] at h
    split at h
    · rename_i ctor
      simp only [Bool.and_eq_true] at h
      simp [argument, h.1, constructorCall_of_fieldwise ctor, arguments_of_field prog P args h.2]
    · exact argument_of_expr (expr_of_field prog P _ h)
  | .int _, h | .bool _, h | .str _, h | .place _, h | .transfer _, h | .copy _, h
  | .method .., h | .unary .., h | .binary .., h | .list .., h | .listInit .., h
  | .withDrops .., h | .temp .., h | .num _, h | .funRef _, h | .callValue .., h =>
    argument_of_expr (expr_of_field prog P _ (by simpa only [fieldArg] using h))

theorem arguments_of_field (prog : Program) (P : List (Name × Ty)) :
    (args : List Expr) → fieldArgs prog P args = true → ∀ ps, arguments prog P args ps = true
  | [], _, _ => by simp [arguments]
  | a :: rest, h, ps => by
    simp only [fieldArgs, Bool.and_eq_true] at h
    simp [arguments, argument_of_field prog P a h.1, arguments_of_field prog P rest h.2]
end

mutual
theorem stmt_of_struct (prog : Program) (L : List Name) (P : List (Name × Ty)) :
    (s : Stmt) → structStmt prog L P s = true → stmt prog L P s = true
  | .decl x t init, h => by
    simp only [structStmt, stmt, Bool.and_eq_true] at h ⊢
    refine ⟨h.1, ?_⟩
    by_cases named : L.contains x = true
    · simp only [named, ite_true, Bool.and_eq_true, List.all_eq_true] at h ⊢
      exact ⟨h.2.1, fun e mem => expr_of_field _ _ e (h.2.2 e mem)⟩
    · simp only [named, Bool.false_eq_true, ite_false, Bool.and_eq_true, Option.all_eq_true] at h ⊢
      exact ⟨h.2.1, fun e eq => ⟨expr_of_field _ _ e (h.2.2 e eq).1, (h.2.2 e eq).2⟩⟩
  | .print args, h => by
    simp only [structStmt, stmt, List.all_eq_true, Bool.and_eq_true] at h ⊢
    exact fun e mem => ⟨expr_of_field _ _ e (h e mem).1, (h e mem).2⟩
  | .ifElse c yes no, h => by
    simp only [structStmt, stmt, Bool.and_eq_true] at h ⊢
    exact ⟨⟨⟨expr_of_field _ _ _ h.1.1.1, h.1.1.2⟩, block_of_struct prog L P yes h.1.2⟩,
      block_of_struct prog L P no h.2⟩
  | .whileLoop c loop, h => by
    simp only [structStmt, stmt, Bool.and_eq_true] at h ⊢
    exact ⟨⟨expr_of_field _ _ _ h.1.1, h.1.2⟩, block_of_struct prog L P loop h.2⟩
  | .expr e, h => by cases e <;> simp [structStmt, stmt] at * <;> grind [expr_of_field]
  | .assign p e, h => by cases p <;> simp [structStmt, stmt] at * <;> grind [expr_of_field]
  | .ret (some e), h => by simp [structStmt, stmt] at * <;> grind [expr_of_field]
  | .pass, h | .ret none, h | .refDecl .., h | .discard _, h | .drop _, h | .dropIfPresent _, h
  | .loopExit _, h => h

theorem block_of_struct (prog : Program) (L : List Name) (P : List (Name × Ty)) :
    (b : List Stmt) → structBlock prog L P b = true → block prog L P b = true
  | [], _ => rfl
  | s :: rest, h => by
    simp only [structBlock, Bool.and_eq_true] at h
    simp [block, stmt_of_struct prog L P s h.1, block_of_struct prog L P rest h.2]
end

/-- The public fragment is the first widening. -/
theorem contains : ∀ prog, StructFunctions prog → StructFunctions.v1 prog :=
  fun _ h => h

end StructFunctions.v1

/-- Every program in the original fieldwise fragment remains covered. -/
theorem StructFunctions.fieldwise.included : ∀ prog, StructFunctions.fieldwise prog → StructFunctions prog := by
  intro prog h
  show StructFunctions.v1 prog
  refine ⟨h.1, fun fd mem => ?_⟩
  have fn := h.2 fd mem
  simp only [StructFunctions.structFun, StructFunctions.v1.function, Bool.and_eq_true] at fn ⊢
  exact ⟨fn.1, StructFunctions.v1.block_of_struct _ _ _ _ fn.2⟩

end MojoGrimoire.Soundness
