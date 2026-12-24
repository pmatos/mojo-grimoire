import MojoGrimoireProofs.Soundness.ScalarFunctions
import MojoGrimoireProofs.Soundness.SourceShape

/-!
The original fieldwise fragment of functions with read-only struct parameters.
It admits scalar field reads and fieldwise constructions as arguments of
calls and of other such constructions. Its grammar is independent of the
internal proof grammar, which can gain new forms without widening this
fragment. Its expressions and arguments belong to the shared grammar.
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
def StructFunctions.fieldwise (prog : Program) : Prop :=
  (∀ sd ∈ prog.structs, declaresDestructor sd = false ∧ elabStruct prog sd = sd) ∧
    ∀ fd ∈ prog.funs, StructFunctions.structFun prog fd = true

namespace StructFunctions

theorem fieldRoot_eq : (p : Place) → fieldRoot p = placeRoot p
  | .field p _ => by simp only [fieldRoot, placeRoot, fieldRoot_eq p]
  | .var _ | .index .. | .transferred _ | .deref .. => rfl

theorem fieldPathTy_eq {prog : Program} (source : SourceShape prog) (t : Ty) :
    (p : Place) → fieldPathTy prog t p = pathTy prog t p
  | .field p f => by
    simp only [fieldPathTy, pathTy, fieldPathTy_eq source t p]
    cases pathTy prog t p with
    | none => rfl
    | some ty =>
      cases ty with
      | struct s =>
        dsimp only
        cases found : findStruct prog s with
        | none =>
          have none : prog.structs.find? (·.name == s) = none := by
            cases first : prog.structs.find? (·.name == s) with
            | none => rfl
            | some sd => rw [Declares.found first] at found; cases found
          simp [none]
        | some sd =>
          have declared := source.plain.declares found
          have name : sd.name = s := eq_of_beq (List.find?_some (p := fun d : StructDecl => d.name == s) declared)
          have own : ownMembers s = false := name ▸ source.members sd declared.mem
          have first : prog.structs.find? (·.name == s) = some sd := declared
          simp only [own, first, Bool.false_or, Option.bind_some]
          cases field : sd.fields.find? (·.1 == f) with
          | none => simp [declaredTy, field]
          | some d =>
            have named : isElementField f = false := by
              have same : d.1 = f := eq_of_beq (List.find?_some (p := fun d : Name × Ty => d.1 == f) field)
              exact same ▸ source.fields sd declared.mem d (List.mem_of_find?_eq_some field)
            simp [named, declaredTy, field]
      | _ => rfl
  | .var _ | .index .. | .transferred _ | .deref .. => rfl

theorem readsField_eq {prog : Program} (source : SourceShape prog) (P : List (Name × Ty)) (p : Place) :
    readsField prog P p = fieldRead prog P p := by
  cases p <;> simp only [readsField, fieldRead, fieldRoot_eq, fieldPathTy_eq source] <;> rfl

/-- A struct that a call of source text constructs and whose fields are integers,
Booleans and structs is one that the proof's grammar constructs field by field. -/
theorem constructs_fieldwise {prog : Program} {f : Name} {sd : StructDecl} (plain : PlainStructs prog)
    (names : ∀ sd ∈ prog.structs, ownMembers sd.name = false)
    (source : sourceCallee prog f = true) (found : findStruct prog f = some sd) (init : sd.init = none)
    (field : sd.fieldwiseInit = true)
    (tys : (sd.fields.all fun d => d.2 == .int || d.2 == .bool || d.2 matches .struct _) = true) :
    constructs prog f = true := by
  have ordinary := sourceCallee_ordinary source
  have first : prog.structs.find? (·.name == f) = some sd := plain.declares found
  simp only [sourceCallee, found, Bool.and_eq_true] at source
  obtain ⟨-, ⟨⟨len, reg⟩, print⟩, own⟩ := source
  simp only [constructs, len, ordinary.named, ordinary.noMethod, first, reg, print, own, init, field, Option.isNone_none,
    Option.any_some, Bool.true_and, List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true']
  exact fun d mem => ⟨List.all_eq_true.mp tys d mem, plain.noTypeValues (fun sd mem => typeValue_of_own (names sd mem))
    (List.mem_of_find?_eq_some first) d mem⟩

mutual
theorem fieldExpr_ops {prog : Program} (source : SourceShape prog) (P : List (Name × Ty)) :
    (e : Expr) → fieldExpr prog P e = true → sourceExpr prog e = true → opExpr prog P e = true
  | .int _, _, _ | .bool _, _, _ => by simp [opExpr]
  | .place (.var _), h, _ => by simpa only [fieldExpr, opExpr] using h
  | .place (.field p f), h, _ => by
    simpa only [fieldExpr, opExpr, readsField_eq source] using h
  | .place (.index ..), h, _ | .place (.transferred _), h, _ | .place (.deref ..), h, _ => by
    simp [fieldExpr, readsField] at h
  | .call f args, h, calls => by
    simp only [fieldExpr, Bool.and_eq_true] at h
    simp only [sourceExpr, Bool.and_eq_true] at calls
    simp only [opExpr, Bool.and_eq_true]
    exact ⟨⟨h.1.1, opFree_of_source h.1.2 calls.1⟩, opActuals_of_args (fieldArgs_ops source P args h.2 calls.2) _⟩
  | .unary _ a, h, calls => by
    simp only [sourceExpr, Bool.and_eq_true] at calls
    simp only [opExpr, calls.1, Bool.true_and]
    exact fieldExpr_ops source P a (by simpa only [fieldExpr] using h) calls.2
  | .binary _ a b, h, calls => by
    simp only [fieldExpr, Bool.and_eq_true] at h
    simp only [sourceExpr, Bool.and_eq_true] at calls
    simp only [opExpr, Bool.and_eq_true]
    exact ⟨fieldExpr_ops source P a h.1 calls.1, fieldExpr_ops source P b h.2 calls.2⟩
  | .num _, h, _ | .str _, h, _ | .transfer _, h, _ | .copy _, h, _ | .method .., h, _ | .list .., h, _
  | .listInit .., h, _ | .withDrops .., h, _ | .temp .., h, _ | .funRef _, h, _ | .callValue .., h, _ => by
    simp [fieldExpr] at h

theorem fieldArg_ops {prog : Program} (source : SourceShape prog) (P : List (Name × Ty)) :
    (e : Expr) → fieldArg prog P e = true → sourceExpr prog e = true → opArg prog P e = true
  | .call f args, h, calls => by
    by_cases ctor : construction prog f = true
    · simp only [fieldArg, ctor, ite_true, Bool.and_eq_true] at h
      have callee : sourceCallee prog f = true ∧ sourceExprs prog args = true := by
        simpa only [sourceExpr, Bool.and_eq_true] using calls
      simp only [construction, Bool.and_eq_true, Option.any_eq_true, Option.isNone_iff_eq_none] at ctor
      obtain ⟨-, sd, found, ⟨⟨⟨field, init⟩, -⟩, tys⟩⟩ := ctor
      have cons : constructs prog f = true := constructs_fieldwise source.plain source.members callee.1 found init field tys
      have params : borrowParams prog f = [] := by simp [borrowParams, found, init]
      simp [opArg, cons, h.1, params, noElementMut, opActuals_nil, fieldArgs_ops source P args h.2 callee.2]
    · simp [fieldArg, ctor] at h
      exact opArg_of_expr (fieldExpr_ops source P (.call f args) h calls)
  | .int _, h, calls | .bool _, h, calls | .place _, h, calls | .unary .., h, calls | .binary .., h, calls =>
    opArg_of_expr (fieldExpr_ops source P _ (by simpa only [fieldArg] using h) calls)
  | .num _, h, _ | .str _, h, _ | .transfer _, h, _ | .copy _, h, _ | .method .., h, _ | .list .., h, _
  | .listInit .., h, _ | .withDrops .., h, _ | .temp .., h, _ | .funRef _, h, _ | .callValue .., h, _ => by
    simp [fieldArg, fieldExpr] at h

theorem fieldArgs_ops {prog : Program} (source : SourceShape prog) (P : List (Name × Ty)) :
    (args : List Expr) → fieldArgs prog P args = true → sourceExprs prog args = true → opArgs prog P args = true
  | [], _, _ => by simp [opArgs]
  | a :: rest, h, calls => by
    simp only [fieldArgs, Bool.and_eq_true] at h
    simp only [sourceExprs, Bool.and_eq_true] at calls
    simp only [opArgs, Bool.and_eq_true]
    exact ⟨fieldArg_ops source P a h.1 calls.1, fieldArgs_ops source P rest h.2 calls.2⟩
end

end StructFunctions

end MojoGrimoire.Soundness
