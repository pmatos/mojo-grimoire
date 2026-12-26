import MojoGrimoire.Check.Need
import MojoGrimoire.Check.OperatorNames
import MojoGrimoire.Elab.TryEarly

/-!
Which expressions may raise, by the types of their operands (#2051).

Elaboration only asks whether some type has a method of a name that raises
(`MojoGrimoire.Elab.exprRaises`), which is enough to place the ends of values
that Mojo destroys. Where a value may not be destroyed, a way out that no call
takes would reject the program, so the method that each call names is looked
up here.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core MojoGrimoire.Elab

/-- The signature of the method that an operator of the operand `a` calls,
when `a` is a value of a struct that declares one. -/
def operatorSig (prog : Program) (env : TyEnv) (m : Name) (a : Expr) : Option FunDecl :=
  match valueTy prog env a with
  | some (.struct s) => (findStruct prog s).bind (findMethod · m)
  | _ => none

/-- Whether the method `m` of the value in the place `p`, called with `args`, raises. -/
def methodRaisesAt (prog : Program) (env : TyEnv) (p : Place) (m : Name) (args : List Expr) : Bool :=
  match placeTyOf prog env p with
  | some (.struct s) => ((findStruct prog s).bind (findMethod · m)).any (·.raises)
  | some (.list _) | some (.array ..) => listMethodName m == "index"
  | _ => methodRaises prog m args

mutual
/-- Whether evaluating `e` may raise, where `env` gives the types of the
variables. -/
def raisesIn (prog : Program) (env : TyEnv) (e : Expr) : Bool :=
  match e with
  | .call f args => callRaises prog f || anyRaisesIn prog env args
  | .method p m args => methodRaisesAt prog env p m args || placeRaisesIn prog env p || anyRaisesIn prog env args
  | .callValue t c args =>
    (match t with | .fn .. => t.callRaises | _ => true) || raisesIn prog env c || anyRaisesIn prog env args
  | .unary op a => (operatorSig prog env (unaryMethod op) a).any (·.raises) || raisesIn prog env a
  | .withDrops a _ _ _ | .temp _ a => raisesIn prog env a
  | .binary op a b =>
    (operatorSig prog env (binaryMethod op) a).any (·.raises) || raisesIn prog env a || raisesIn prog env b
  | .list _ es | .listInit _ es => anyRaisesIn prog env es
  | .place p | .transfer p | .copy p => placeRaisesIn prog env p
  | .funRef _ | .int _ | .num _ | .bool _ | .str _ => false

/-- Whether evaluating one of `es` may raise. -/
def anyRaisesIn (prog : Program) (env : TyEnv) (es : List Expr) : Bool :=
  match es with
  | [] => false
  | e :: es => raisesIn prog env e || anyRaisesIn prog env es

/-- Whether reaching the place `p` may raise. -/
def placeRaisesIn (prog : Program) (env : TyEnv) (p : Place) : Bool :=
  match p with
  | .var _ => false
  | .field b _ | .transferred b => placeRaisesIn prog env b
  | .index b i => placeRaisesIn prog env b || raisesIn prog env i
  | .deref _ e => raisesIn prog env e
end

/-- Whether the statement `s`, which holds no block, may raise. -/
def stmtRaisesIn (prog : Program) (env : TyEnv) (s : Stmt) : Bool :=
  match s with
  | .decl _ _ e | .ret e => e.any (raisesIn prog env)
  | .refDecl _ e | .expr e | .discard e => raisesIn prog env e
  | .assign p e => placeRaisesIn prog env p || raisesIn prog env e
  | .print es => anyRaisesIn prog env es
  | _ => false

end MojoGrimoire.Check
