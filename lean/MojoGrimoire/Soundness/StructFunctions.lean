import MojoGrimoire.Soundness.ScalarFunctions
import MojoGrimoire.Check.EnvCases

/-!
The initial public fragment of functions with read-only struct parameters.
It admits scalar field reads and fieldwise constructions as arguments of
calls and of other such constructions. Its grammar is independent of the
internal proof grammar, which can gain new forms without widening this
fragment. The inclusion proof connects the two grammars.
-/

namespace MojoGrimoire.Soundness

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Elab

namespace StructFunctions

/-- Whether a call of `f` constructs a struct of the fragment: a struct of
the program, `@fieldwise_init`, with no `__init__`, not used by value,
whose fields are `Int`s, `Bool`s or structs, and whose name names no
method and is not `len`, so that no construction takes a list. -/
def construction (prog : Program) (f : Name) : Bool :=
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
def fieldRoot : Place → Option Name
  | .var x => some x
  | .field q _ => fieldRoot q
  | _ => none

/-- The type of the place of fields `p` whose variable has the type `t`:
each field is one that the struct of the type before it declares. -/
def fieldPathTy (prog : Program) (t : Ty) : Place → Option Ty
  | .var _ => some t
  | .field q f => match fieldPathTy prog t q with
    | some (.struct s) => (findStruct prog s).bind fun sd =>
      (sd.fields.find? (·.1 == f)).map (·.2)
    | _ => none
  | _ => none

/-- Whether the place `p` reads an `Int` or a `Bool` field of one of the
struct parameters `P`, through any number of fields. -/
def readsField (prog : Program) (P : List (Name × Ty)) : Place → Bool
  | p@(.field ..) => match fieldRoot p with
    | some x => match P.lookup x with
      | some t => (fieldPathTy prog t p).any fun u => u == .int || u == .bool
      | none => false
    | none => false
  | _ => false

mutual
/-- The expressions of the fragment in a function whose struct parameters
are `P`, where a scalar value goes: a literal, a variable that is no
struct parameter, a field read, a call of a function of the program, or of
the standard library's `len`, with arguments of the fragment, or an
operator on expressions of the fragment. -/
def fieldExpr (prog : Program) (P : List (Name × Ty)) : Expr → Bool
  | .int _ | .bool _ => true
  | .place (.var x) => (P.lookup x).isNone
  | .place p => readsField prog P p
  | .call f args => (P.lookup f).isNone && structFree prog f && fieldArgs prog P args
  | .unary _ a => fieldExpr prog P a
  | .binary _ a b => fieldExpr prog P a && fieldExpr prog P b
  | _ => false

/-- An argument of a call or of a construction: an expression of the
fragment, or a construction of a struct of the fragment whose arguments
are arguments of the fragment. -/
def fieldArg (prog : Program) (P : List (Name × Ty)) : Expr → Bool
  | .call f args =>
    if construction prog f then (P.lookup f).isNone && fieldArgs prog P args
    else fieldExpr prog P (.call f args)
  | e => fieldExpr prog P e

/-- The arguments of a call or of a construction. -/
def fieldArgs (prog : Program) (P : List (Name × Ty)) : List Expr → Bool
  | [] => true
  | a :: rest => fieldArg prog P a && fieldArgs prog P rest
end

/-- The elements of a list literal that initializes a variable. -/
def listLiteralElems : Option Expr → List Expr
  | some (.list _ es) => es
  | _ => []

mutual
/-- The statements of the fragment, in a function of the program `prog`
whose list variables are `L` and whose struct parameters are `P`: those
of the fragment of list locals, with expressions of this fragment, none
of which names a list variable but as the argument of `len`, and no
declaration or assignment of a variable named like a struct parameter.
List literal elements retain the grammar of the list-local fragment. -/
def structStmt (prog : Program) (L : List Name) (P : List (Name × Ty)) : Stmt → Bool
  | .pass => true
  | .expr (.call f args) => fieldExpr prog P (.call f args) && avoids prog L (.call f args)
  | .ret none => true
  | .ret (some e) => fieldExpr prog P e && avoids prog L e
  | .decl x t init =>
    (P.lookup x).isNone && if L.contains x then
      listInit prog t init && init.all (avoids prog L) && (listLiteralElems init).all (fieldExpr prog P)
    else (t == .int || t == .bool) && init.all fun e => fieldExpr prog P e && avoids prog L e
  | .assign (.var x) e => (P.lookup x).isNone && fieldExpr prog P e && avoids prog L e
  | .print args => args.all fun e => fieldExpr prog P e && avoids prog L e
  | .ifElse c yes no =>
    fieldExpr prog P c && avoids prog L c && structBlock prog L P yes && structBlock prog L P no
  | .whileLoop c body => fieldExpr prog P c && avoids prog L c && structBlock prog L P body
  | _ => false

/-- A block of statements of the fragment. -/
def structBlock (prog : Program) (L : List Name) (P : List (Name × Ty)) : List Stmt → Bool
  | [] => true
  | s :: rest => structStmt prog L P s && structBlock prog L P rest
end

/-- A function of the fragment: it takes scalar parameters and struct
parameters, none named like one of its list variables, returns `None`,
an `Int` or a `Bool`, has no origin, and its body is in the fragment's
grammar. -/
def structFun (prog : Program) (fd : FunDecl) : Bool :=
  fd.params.all (fun prm => (scalarParam prm || structParam prog prm) &&
      !(listNamesBlock fd.body).contains prm.name) &&
    (fd.result == .noneType || fd.result == .int || fd.result == .bool) && fd.origin.isNone &&
    structBlock prog (listNamesBlock fd.body) (structParams prog fd) fd.body

end StructFunctions

/-- A program of functions that admit read-only struct parameters, beside
struct declarations with no destructor that elaborate to themselves. -/
def StructFunctions (prog : Program) : Prop :=
  (∀ sd ∈ prog.structs, declaresDestructor sd = false ∧ elabStruct prog sd = sd) ∧
    ∀ fd ∈ prog.funs, StructFunctions.structFun prog fd = true

namespace StructFunctions

theorem fieldRoot_eq : (p : Place) → fieldRoot p = placeRoot p
  | .field p _ => by simp only [fieldRoot, placeRoot, fieldRoot_eq p]
  | .var _ | .index .. | .transferred _ => rfl

theorem fieldPathTy_eq (prog : Program) (t : Ty) :
    (p : Place) → fieldPathTy prog t p = pathTy prog t p
  | .field p f => by
    simp only [fieldPathTy, pathTy, fieldPathTy_eq prog t p]
    cases pathTy prog t p with
    | none => rfl
    | some ty =>
      cases ty with
      | struct s =>
        cases found : findStruct prog s with
        | none => simp [found]
        | some sd =>
          simp only [found, Option.bind_some]
          apply Option.ext
          intro u
          exact Check.fieldTy_some.symm
      | _ => rfl
  | .var _ | .index .. | .transferred _ => rfl

theorem readsField_eq (prog : Program) (P : List (Name × Ty)) (p : Place) :
    readsField prog P p = fieldRead prog P p := by
  cases p <;> simp only [readsField, fieldRead, fieldRoot_eq, fieldPathTy_eq] <;> rfl

mutual
theorem fieldExpr_ops (prog : Program) (P : List (Name × Ty)) :
    (e : Expr) → fieldExpr prog P e = true → opExpr prog P e = true
  | .int _, _ | .bool _, _ => by simp [opExpr]
  | .place (.var _), h => by simpa only [fieldExpr, opExpr] using h
  | .place (.field p f), h => by
    simpa only [fieldExpr, opExpr, readsField_eq] using h
  | .place (.index ..), h | .place (.transferred _), h => by
    simp [fieldExpr, readsField] at h
  | .call f args, h => by
    simp only [fieldExpr, Bool.and_eq_true] at h
    simp only [opExpr, Bool.and_eq_true]
    exact ⟨h.1, fieldArgs_ops prog P args h.2⟩
  | .unary _ a, h => by
    simpa only [opExpr] using fieldExpr_ops prog P a (by simpa only [fieldExpr] using h)
  | .binary _ a b, h => by
    simp only [fieldExpr, Bool.and_eq_true] at h
    simp only [opExpr, Bool.and_eq_true]
    exact ⟨fieldExpr_ops prog P a h.1, fieldExpr_ops prog P b h.2⟩
  | .str _, h | .transfer _, h | .copy _, h | .method .., h | .list .., h
  | .listInit .., h | .withDrops .., h | .temp .., h => by
    simp [fieldExpr] at h

theorem fieldArg_ops (prog : Program) (P : List (Name × Ty)) :
    (e : Expr) → fieldArg prog P e = true → opArg prog P e = true
  | .call f args, h => by
    have same : construction prog f = constructs prog f := rfl
    by_cases ctor : construction prog f = true
    · simp only [fieldArg, ctor, ite_true, Bool.and_eq_true] at h
      simp only [opArg, ← same, ctor, ite_true, Bool.and_eq_true]
      exact ⟨h.1, fieldArgs_ops prog P args h.2⟩
    · simp [fieldArg, ctor] at h
      exact opArg_of_expr (fieldExpr_ops prog P (.call f args) h)
  | .int _, h | .bool _, h | .str _, h | .place _, h | .transfer _, h | .copy _, h
  | .method .., h | .unary .., h | .binary .., h | .list .., h | .listInit .., h
  | .withDrops .., h | .temp .., h =>
    opArg_of_expr (fieldExpr_ops prog P _ (by simpa only [fieldArg] using h))

theorem fieldArgs_ops (prog : Program) (P : List (Name × Ty)) :
    (args : List Expr) → fieldArgs prog P args = true → opArgs prog P args = true
  | [], _ => by simp [opArgs]
  | a :: rest, h => by
    simp only [fieldArgs, Bool.and_eq_true] at h
    simp only [opArgs, Bool.and_eq_true]
    exact ⟨fieldArg_ops prog P a h.1, fieldArgs_ops prog P rest h.2⟩
end

theorem fieldExpr_all_ops (prog : Program) (P : List (Name × Ty)) {args : List Expr}
    (h : args.all (fieldExpr prog P) = true) : args.all (opExpr prog P) = true := by
  rw [List.all_eq_true] at h ⊢
  exact fun e he => fieldExpr_ops prog P e (h e he)

mutual
theorem structStmt_ops (prog : Program) (L : List Name) (P : List (Name × Ty)) :
    (s : Stmt) → structStmt prog L P s = true → opStmt prog L P s = true
  | .pass, _ | .ret none, _ => rfl
  | .expr (.call f args), h => by
    simp only [structStmt, Bool.and_eq_true] at h
    simp only [opStmt, Bool.and_eq_true]
    exact ⟨fieldExpr_ops prog P (.call f args) h.1, h.2⟩
  | .ret (some e), h => by
    simp only [structStmt, Bool.and_eq_true] at h
    simp only [opStmt, Bool.and_eq_true]
    exact ⟨fieldExpr_ops prog P e h.1, h.2⟩
  | .decl x t init, h => by
    simp only [structStmt, Bool.and_eq_true] at h
    simp only [opStmt, Bool.and_eq_true]
    refine ⟨h.1, ?_⟩
    by_cases list : L.contains x = true
    · simp only [list, ite_true, Bool.and_eq_true] at h ⊢
      have same : listLiteralElems init = initElems init := rfl
      exact ⟨h.2.1, same ▸ fieldExpr_all_ops prog P h.2.2⟩
    · simp only [list, Bool.false_eq_true, ite_false, Bool.and_eq_true] at h ⊢
      refine ⟨h.2.1, ?_⟩
      cases init with
      | none => rfl
      | some e =>
        simp only [Option.all_some, Bool.and_eq_true] at h ⊢
        exact ⟨fieldExpr_ops prog P e h.2.2.1, h.2.2.2⟩
  | .assign (.var x) e, h => by
    simp only [structStmt, Bool.and_eq_true] at h
    simp only [opStmt, Bool.and_eq_true]
    exact ⟨⟨h.1.1, fieldExpr_ops prog P e h.1.2⟩, h.2⟩
  | .print args, h => by
    simp only [structStmt, List.all_eq_true, Bool.and_eq_true] at h
    simp only [opStmt, List.all_eq_true, Bool.and_eq_true]
    exact fun e he => ⟨fieldExpr_ops prog P e (h e he).1, (h e he).2⟩
  | .ifElse c yes no, h => by
    simp only [structStmt, Bool.and_eq_true] at h
    simp only [opStmt, Bool.and_eq_true]
    exact ⟨⟨⟨fieldExpr_ops prog P c h.1.1.1, h.1.1.2⟩,
      structBlock_ops prog L P yes h.1.2⟩, structBlock_ops prog L P no h.2⟩
  | .whileLoop c body, h => by
    simp only [structStmt, Bool.and_eq_true] at h
    simp only [opStmt, Bool.and_eq_true]
    exact ⟨⟨fieldExpr_ops prog P c h.1.1, h.1.2⟩, structBlock_ops prog L P body h.2⟩
  | .expr (.int _), h | .expr (.bool _), h | .expr (.str _), h | .expr (.place _), h
  | .expr (.transfer _), h | .expr (.copy _), h | .expr (.method ..), h | .expr (.unary ..), h
  | .expr (.binary ..), h | .expr (.list ..), h | .expr (.listInit ..), h
  | .expr (.withDrops ..), h | .expr (.temp ..), h
  | .assign (.field ..) _, h | .assign (.index ..) _, h | .assign (.transferred _) _, h
  | .refDecl .., h | .discard _, h | .drop _, h | .dropIfPresent _, h => by
    simp [structStmt] at h

theorem structBlock_ops (prog : Program) (L : List Name) (P : List (Name × Ty)) :
    (body : List Stmt) → structBlock prog L P body = true → opBlock prog L P body = true
  | [], _ => rfl
  | s :: rest, h => by
    simp only [structBlock, Bool.and_eq_true] at h
    simp only [opBlock, Bool.and_eq_true]
    exact ⟨structStmt_ops prog L P s h.1, structBlock_ops prog L P rest h.2⟩
end

/-- Every program in the public fragment is in the shared proof grammar. -/
theorem ops {prog : Program} (h : StructFunctions prog) : OpFunctions prog := by
  refine ⟨h.1, fun fd mem => ?_⟩
  have fn := h.2 fd mem
  have sameParam : structParam prog = Soundness.structParam prog := rfl
  have sameParams : structParams prog fd = Soundness.structParams prog fd := rfl
  simp only [structFun, Bool.and_eq_true, sameParam, sameParams] at fn
  simp only [opFun, Bool.and_eq_true]
  exact ⟨fn.1, structBlock_ops prog _ _ fd.body fn.2⟩

end StructFunctions

/-- Accepted source programs in the fragment run safely after their one
elaboration, for every amount of fuel. -/
theorem soundStructFunctions : SoundOnSource StructFunctions :=
  fun p fragment accepted fuel => runOpFunctions p fragment.ops accepted fuel _

end MojoGrimoire.Soundness
