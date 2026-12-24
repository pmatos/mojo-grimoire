import MojoGrimoire.Parse.InferExpr
import MojoGrimoire.Parse.Shadows

/-!
The type `type_of(e)` (#1509).

It is the type of the value of `e`, an expression that is checked where the
type stands and never run. So a variable in it may have been moved, or may
have no value yet. The parser reads the type as the one named by its text,
as it does a type with values in brackets, and inference puts the type of
`e` in its place, from the types of the variables in scope there. A type
whose expression has no type stays as it is, the name of no type, which the
checker rejects.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- The expression of the type named `s`, when it is `type_of(e)`. -/
def typeOfOperand? (s : Name) : Option Expr := do
  guard (s.startsWith "type_of(")
  let toks ← (lex ((s.drop "type_of".length).toString)).toOption
  let (e, rest) ← ((expr (10 * toks.length + 100)).run { toks, lines := [], bodies := [] }).toOption
  guard (rest.toks.all (·.tok == .newline))
  pure e

/-- The names of a program that the variables of `env` have, the innermost
first, each with the name it stands under (`shadowName`). -/
def TyEnv.sourceNames (env : TyEnv) : List (Name × Name) :=
  env.vars.map fun (x, _) => ((x.splitOn "$shadow").headD x, x)

/-- The type of the value of `e`, the operand of a `type_of`, where the
variables of `env` are in scope. -/
def TyEnv.operandType (prog : Program) (env : TyEnv) (e : Expr) : Option Ty :=
  (inferExpr prog env .unknown (Expr.unshadow [env.sourceNames] e)).2

/-- The type `t` with each `type_of(e)` in it replaced by the type of `e`
where the variables of `env` are in scope. -/
def TyEnv.typesOf (prog : Program) (env : TyEnv) : Ty → Ty
  | .struct s => ((typeOfOperand? s).bind (env.operandType prog)).getD (.struct s)
  | .list t => .list (env.typesOf prog t)
  | .array t n => .array (env.typesOf prog t) n
  | t => t

mutual
/-- Whether the model tells that the operand `e` of a `type_of` has no
error: inference gives the type of an expression, and does not check it. The
operands of an operator are of one type, a literal number of any, and the
arguments of a call have the types of its parameters. -/
def TyEnv.plainOperand (prog : Program) (env : TyEnv) : Expr → Bool
  | .int _ | .num _ | .bool _ | .str _ | .transfer _ | .copy _ => true
  | .place p => !(p matches .deref ..)
  | .unary _ a => env.plainOperand prog a
  | .binary _ a b =>
    let number (e : Expr) := e matches .int _ | .num _
    let (t, u) := (env.operandType prog a, env.operandType prog b)
    env.plainOperand prog a && env.plainOperand prog b &&
      (t == u || number a && u.any (·.isNum) || number b && t.any (·.isNum))
  | .call f args =>
    env.plainOperands prog args &&
      ((Check.callSig prog f).toOption.any fun sig =>
        sig.params.map (some ·.ty) == args.map (env.operandType prog))
  | .method p _ args => !(p matches .deref ..) && args.isEmpty
  | .list _ es => !es.isEmpty && env.plainOperands prog es
  | _ => false

/-- Whether each of the operands `es` has no error. -/
def TyEnv.plainOperands (prog : Program) (env : TyEnv) : List Expr → Bool
  | [] => true
  | e :: es => env.plainOperand prog e && env.plainOperands prog es
end

/-- What puts a declaration of the type `t` outside the subset: the type of
a literal number, which has one value, or one of an expression that the
model does not check. -/
def TyEnv.typeOfOutside (prog : Program) (env : TyEnv) : Ty → Option String
  | .struct s => do
    let e ← typeOfOperand? s
    if e matches .int _ | .num _ then return "the type of a literal number"
    if env.plainOperand prog e then none else return "`type_of` of an expression with calls or mixed operands"
  | .list t | .array t _ => env.typeOfOutside prog t
  | _ => none

/-- The function `fd` with each `type_of(e)` in the types of its parameters
and of its result replaced. A parameter is in scope after its own type. -/
def FunDecl.typesOf (prog : Program) (fd : FunDecl) : FunDecl :=
  let start : List Param × TyEnv := ([], { vars := [], resolved := [] })
  let (params, env) := fd.params.foldl (init := start) fun (ps, env) p =>
    let t := env.typesOf prog p.ty
    ({ p with ty := t } :: ps, env.push p.name t)
  { fd with params := params.reverse, result := env.typesOf prog fd.result }

/-- What puts the types of the parameters of `fd` and of its result outside
the subset (`TyEnv.typeOfOutside`). -/
def FunDecl.typeOfOutside (prog : Program) (fd : FunDecl) : Option String :=
  let (found, env) := fd.params.foldl (init := (none, ({ vars := [], resolved := [] } : TyEnv)))
    fun (found, env) p => (found <|> env.typeOfOutside prog p.ty, env.push p.name (env.typesOf prog p.ty))
  found <|> env.typeOfOutside prog fd.result

/-- The program `prog` with each `type_of(e)` in the types that its
functions and its structs declare replaced. -/
def signatureTypesOf (prog : Program) : Program :=
  let fields : TyEnv := { vars := [], resolved := [] }
  { prog with
    structs := prog.structs.map fun sd =>
      { sd with fields := sd.fields.map fun (f, t) => (f, fields.typesOf prog t)
                init := sd.init.map (FunDecl.typesOf prog)
                replacedInits := sd.replacedInits.map (FunDecl.typesOf prog)
                methods := sd.methods.map (FunDecl.typesOf prog) }
    funs := prog.funs.map (FunDecl.typesOf prog) }

end MojoGrimoire.Parse
