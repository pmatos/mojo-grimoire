import MojoGrimoireProofs.Soundness.ScalarFunctions
import MojoGrimoireProofs.Check.EnvCases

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

end MojoGrimoire.Soundness
