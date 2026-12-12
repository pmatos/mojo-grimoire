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

/-- An expression of the public fragment is an argument of it. -/
theorem fieldArg_of_expr {prog : Program} {P : List (Name × Ty)} {e : Expr}
    (h : fieldExpr prog P e = true) : fieldArg prog P e = true := by
  cases e with
  | call f args =>
    have free : structFree prog f = true := by simp only [fieldExpr, Bool.and_eq_true] at h; exact h.1.2
    simp [fieldArg, construction, findStruct_free free, h]
  | _ => simpa [fieldArg] using h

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
    exact ⟨h.1, opActuals_of_args (fieldArgs_ops prog P args h.2) _⟩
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
    by_cases ctor : construction prog f = true
    · simp only [fieldArg, ctor, ite_true, Bool.and_eq_true] at h
      have parts := ctor
      simp only [construction, Bool.and_eq_true, Option.any_eq_true, Option.isNone_iff_eq_none] at parts
      obtain ⟨⟨len, method⟩, sd, found, ⟨⟨⟨field, init⟩, reg⟩, tys⟩⟩ := parts
      have cons : constructs prog f = true := by
        simp only [constructs, len, method, found, reg, init, field, Option.isNone_none,
          Option.any_some, Bool.true_and]
        exact tys
      have params : borrowParams prog f = [] := by simp [borrowParams, found, init]
      simp [opArg, cons, h.1, params, noElementMut, opActuals_nil, fieldArgs_ops prog P args h.2]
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

/-- The arguments of a call of the public fragment read no list element. -/
theorem fieldArgs_noElemMut {prog : Program} {P : List (Name × Ty)} {f : Name} {args : List Expr}
    (h : fieldArgs prog P args = true) : opNoElemMut prog f args = true := by
  apply opNoElemMut_noElem
  induction args with
  | nil => simp
  | cons a rest ih =>
    simp only [fieldArgs, Bool.and_eq_true] at h
    rintro b mem p i rfl
    rcases List.mem_cons.mp mem with eq | mem
    · simp [← eq, fieldArg, fieldExpr, readsField] at h
    · exact ih h.2 _ mem p i rfl

mutual
/-- An argument of the public fragment that avoids the list variables uses
them within the shared grammar. -/
theorem fieldArg_uses {prog : Program} {L : List Name} {P : List (Name × Ty)} :
    (e : Expr) → fieldArg prog P e = true → avoids prog L e = true → opListUses prog L [] e = true
  | .int _, _, _ | .bool _, _, _ | .place (.field ..), _, _ => by simp [opListUses]
  | .place (.var _), _, avoid => by simpa [opListUses, avoids] using avoid
  | .call f args, h, avoid => by
    have fields : fieldArgs prog P args = true := by
      simp only [fieldArg, fieldExpr] at h
      split at h <;> simp_all
    simp only [avoids, Bool.or_eq_true] at avoid
    simp only [opListUses, Bool.or_eq_true]
    rcases avoid with len | elems
    · exact .inl len
    · simp [fieldArgs_noElemMut fields, fieldArgs_uses args fields elems]
  | .unary _ a, h, avoid => by
    simp only [fieldArg, fieldExpr, avoids] at h avoid
    simpa only [opListUses] using fieldArg_uses a (fieldArg_of_expr h) avoid
  | .binary _ a b, h, avoid => by
    simp only [fieldArg, fieldExpr, avoids, Bool.and_eq_true] at h avoid
    simp [opListUses, fieldArg_uses a (fieldArg_of_expr h.1) avoid.1,
      fieldArg_uses b (fieldArg_of_expr h.2) avoid.2]
  | .place (.index ..), h, _ | .place (.transferred _), h, _ => by
    simp [fieldArg, fieldExpr, readsField] at h
  | .str _, h, _ | .transfer _, h, _ | .copy _, h, _ | .method .., h, _ | .list .., h, _
  | .listInit .., h, _ | .withDrops .., h, _ | .temp .., h, _ => by
    simp [fieldArg, fieldExpr] at h

/-- Arguments of the public fragment that avoid the list variables use
them within the shared grammar. -/
theorem fieldArgs_uses {prog : Program} {L : List Name} {P : List (Name × Ty)} :
    (args : List Expr) → fieldArgs prog P args = true → avoidsList prog L args = true →
      opListUsesArgs prog L [] args = true
  | [], _, _ => by simp [opListUsesArgs]
  | a :: rest, h, avoid => by
    simp only [fieldArgs, avoidsList, Bool.and_eq_true] at h avoid
    simp [opListUsesArgs, fieldArg_uses a h.1 avoid.1, fieldArgs_uses rest h.2 avoid.2]
end

/-- An expression of the public fragment that avoids the list variables
passes the checks that the shared grammar makes of an operand. -/
theorem fieldExpr_operand {prog : Program} {L : List Name} {P : List (Name × Ty)} {e : Expr}
    (h : fieldExpr prog P e = true) (avoid : avoids prog L e = true) :
    opExpr prog P e = true ∧ opListUses prog L [] e = true :=
  ⟨fieldExpr_ops prog P e h, fieldArg_uses e (fieldArg_of_expr h) avoid⟩

mutual
theorem structStmt_ops (prog : Program) (L : List Name) (P : List (Name × Ty)) :
    (s : Stmt) → structStmt prog L P s = true → opStmt prog L [] P s = true
  | .pass, _ | .ret none, _ => rfl
  | .expr (.call f args), h => by
    simp only [structStmt, Bool.and_eq_true] at h
    simp only [opStmt, Bool.or_eq_true, Bool.and_eq_true]
    exact .inl (fieldExpr_operand h.1 h.2)
  | .ret (some e), h => by
    simp only [structStmt, Bool.and_eq_true] at h
    simp only [opStmt, Bool.and_eq_true]
    exact fieldExpr_operand h.1 h.2
  | .decl x t init, h => by
    simp only [structStmt, Bool.and_eq_true] at h
    simp only [opStmt, Bool.and_eq_true]
    refine ⟨⟨h.1, by simp⟩, ?_⟩
    by_cases list : L.contains x = true
    · simp only [list, ite_true, Bool.and_eq_true] at h ⊢
      obtain ⟨u, es, rfl, rfl, elem, scalar, -⟩ := listInit_parts h.2.1.1
      have fields := List.all_eq_true.mp h.2.2
      have avoid := avoids_list (by simpa using h.2.1.2)
      apply Bool.or_eq_true_iff.mpr
      left
      simp only [opListInit, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.all_eq_true]
      exact ⟨⟨elem, trivial⟩, fun e mem => fieldExpr_operand (fields e mem) (avoid e mem)⟩
    · simp only [list, Bool.false_eq_true, ite_false, Bool.and_eq_true] at h ⊢
      refine ⟨h.2.1, ?_⟩
      cases init with
      | none => rfl
      | some e =>
        simp only [Option.all_some, Bool.and_eq_true] at h ⊢
        exact Bool.or_eq_true_iff.mpr (.inl (Bool.and_eq_true_iff.mpr (fieldExpr_operand h.2.2.1 h.2.2.2)))
  | .assign (.var x) e, h => by
    simp only [structStmt, Bool.and_eq_true] at h
    simp only [opStmt, Bool.and_eq_true]
    exact ⟨h.1.1, Bool.or_eq_true_iff.mpr (.inl (Bool.and_eq_true_iff.mpr (fieldExpr_operand h.1.2 h.2)))⟩
  | .print args, h => by
    simp only [structStmt, List.all_eq_true, Bool.and_eq_true] at h
    simp only [opStmt, List.all_eq_true, Bool.and_eq_true]
    intro e he
    obtain ⟨shape, uses⟩ := fieldExpr_operand (h e he).1 (h e he).2
    exact ⟨opPrintExpr_iff.mpr (.inl shape), uses⟩
  | .ifElse c yes no, h => by
    simp only [structStmt, Bool.and_eq_true] at h
    simp only [opStmt, Bool.and_eq_true]
    exact ⟨⟨fieldExpr_operand h.1.1.1 h.1.1.2,
      structBlock_ops prog L P yes h.1.2⟩, structBlock_ops prog L P no h.2⟩
  | .whileLoop c body, h => by
    simp only [structStmt, Bool.and_eq_true] at h
    simp only [opStmt, Bool.and_eq_true]
    exact ⟨fieldExpr_operand h.1.1 h.1.2, structBlock_ops prog L P body h.2⟩
  | .expr (.int _), h | .expr (.bool _), h | .expr (.str _), h | .expr (.place _), h
  | .expr (.transfer _), h | .expr (.copy _), h | .expr (.method ..), h | .expr (.unary ..), h
  | .expr (.binary ..), h | .expr (.list ..), h | .expr (.listInit ..), h
  | .expr (.withDrops ..), h | .expr (.temp ..), h
  | .assign (.field ..) _, h | .assign (.index ..) _, h | .assign (.transferred _) _, h
  | .refDecl .., h | .discard _, h | .drop _, h | .dropIfPresent _, h => by
    simp [structStmt] at h

theorem structBlock_ops (prog : Program) (L : List Name) (P : List (Name × Ty)) :
    (body : List Stmt) → structBlock prog L P body = true → opBlock prog L [] P body = true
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
  have ops := structBlock_ops prog _ _ fd.body fn.2
  have refs := refNamesBlock_of_op prog _ _ _ ops
  simp only [opFun, refs, List.contains_nil, Bool.not_false, Bool.and_true, Bool.and_eq_true]
  exact ⟨fn.1, ops⟩

end StructFunctions

/-- Accepted source programs in the fragment run safely after their one
elaboration, for every amount of fuel. -/
theorem soundStructFunctions : SoundOnSource StructFunctions :=
  fun p fragment accepted fuel => runOpFunctions p fragment.ops accepted fuel _

end MojoGrimoire.Soundness
