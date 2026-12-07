import MojoGrimoire.Soundness.StructReadCheck

/-!
The expressions of the struct fragment, in a function whose `read` struct
parameters are `P`, each with its type. They are the scalar expressions,
whose calls run no code of a struct, with two more forms:

- a read of a field of a struct parameter, `p.f` or `p.f.g`, of an `Int`
  or a `Bool` field, wherever a scalar operand goes;
- a construction `S(args)` of a struct that is `@fieldwise_init`, declares
  no `__init__` and is not used by value, as the argument of a call, or of
  another construction.

A struct parameter is named only as the variable of a field read, never
as a variable or a callee.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check

/-- Whether a call of `f` constructs a struct of the fragment: a struct of
the program, `@fieldwise_init`, with no `__init__`, not used by value,
whose name names no method. -/
def constructs (prog : Program) (f : Name) : Bool :=
  (calleeMethod f).isNone &&
    (findStruct prog f).any fun sd => sd.fieldwiseInit && sd.init.isNone && !sd.registerPassable

/-- A `read` parameter of a struct type of the program that is not used by
value. -/
def structParam (prog : Program) (prm : Param) : Bool :=
  prm.conv == .read && match prm.ty with
    | .struct s => (findStruct prog s).any (!·.registerPassable)
    | _ => false

/-- Whether the place `p` reads an `Int` or a `Bool` field of one of the
struct parameters `P`, through any number of fields. -/
def fieldRead (prog : Program) (P : List (Name × Ty)) (p : Place) : Bool :=
  match p, fieldSteps p with
  | .field .., some (x, _) =>
    match P.lookup x with
    | some t => (typeOfPath prog t p).any fun u => u == .int || u == .bool
    | none => false
  | _, _ => false

mutual
/-- The expressions of the fragment in a function whose struct parameters
are `P`, where a scalar value goes. -/
def fieldExpr (prog : Program) (P : List (Name × Ty)) : Expr → Bool
  | .int _ | .bool _ => true
  | .place (.var x) => (P.lookup x).isNone
  | .place p => fieldRead prog P p
  | .call f args => (P.lookup f).isNone && structFree prog f && fieldArgs prog P args
  | .unary _ a => fieldExpr prog P a
  | .binary _ a b => fieldExpr prog P a && fieldExpr prog P b
  | _ => false

/-- An argument of a call or of a construction: an expression of the
fragment, or a construction of a struct of the fragment. -/
def fieldArg (prog : Program) (P : List (Name × Ty)) : Expr → Bool
  | .call f args =>
    if constructs prog f then (P.lookup f).isNone && fieldArgs prog P args else fieldExpr prog P (.call f args)
  | e => fieldExpr prog P e

/-- The arguments of a call or of a construction. -/
def fieldArgs (prog : Program) (P : List (Name × Ty)) : List Expr → Bool
  | [] => true
  | a :: rest => fieldArg prog P a && fieldArgs prog P rest
end

/-- The arguments are in the fragment when each one is. -/
theorem fieldArgs_eq_all (prog : Program) (P : List (Name × Ty)) (args : List Expr) :
    fieldArgs prog P args = args.all (fieldArg prog P) := by
  induction args with
  | nil => simp [fieldArgs]
  | cons a rest ih => simp [fieldArgs, ih]

/-- An expression of the fragment is an argument of it. -/
theorem fieldArg_of_expr {prog : Program} {P : List (Name × Ty)} {e : Expr}
    (h : fieldExpr prog P e = true) : fieldArg prog P e = true := by
  cases e with
  | call f args =>
    have free : structFree prog f = true := by simp only [fieldExpr, Bool.and_eq_true] at h; exact h.1.2
    have notCons : constructs prog f = false := by
      simp [constructs, findStruct_free free]
    simp [fieldArg, notCons, h]
  | _ => simpa [fieldArg] using h

mutual
/-- A scalar expression whose calls run no code of a struct is an
expression of the fragment in a function with no struct parameters. -/
theorem fieldExpr_of_scalar {prog : Program} : (e : Expr) → scalarExpr e = true →
    callsFree prog e = true → fieldExpr prog [] e = true
  | .int _, _, _ | .bool _, _, _ | .place (.var _), _, _ => by simp [fieldExpr]
  | .call f args, scalar, free => by
    simp only [callsFree, Bool.and_eq_true] at free
    simp [fieldExpr, free.1, List.lookup, fieldArgs_of_scalar args (scalarCall_args scalar) free.2]
  | .unary _ a, scalar, free => by simpa [fieldExpr] using fieldExpr_of_scalar a scalar free
  | .binary _ a b, scalar, free => by
    simp only [scalarExpr, Bool.and_eq_true] at scalar
    simp only [callsFree, Bool.and_eq_true] at free
    simp [fieldExpr, fieldExpr_of_scalar a scalar.1 free.1, fieldExpr_of_scalar b scalar.2 free.2]
  | .place (.field ..), scalar, _ | .place (.index ..), scalar, _
  | .place (.transferred _), scalar, _ | .str _, scalar, _ | .transfer _, scalar, _
  | .copy _, scalar, _ | .method .., scalar, _ | .list .., scalar, _
  | .listInit .., scalar, _ | .withDrops .., scalar, _ | .temp .., scalar, _ => by
    simp [scalarExpr] at scalar

/-- Scalar arguments whose calls run no code of a struct are arguments of
the fragment in a function with no struct parameters. -/
theorem fieldArgs_of_scalar {prog : Program} : (args : List Expr) → scalarArgs args = true →
    callsFreeArgs prog args = true → fieldArgs prog [] args = true
  | [], _, _ => by simp [fieldArgs]
  | a :: rest, scalar, free => by
    simp only [scalarArgs, Bool.and_eq_true] at scalar
    simp only [callsFreeArgs, Bool.and_eq_true] at free
    simp [fieldArgs, fieldArg_of_expr (fieldExpr_of_scalar a scalar.1 free.1),
      fieldArgs_of_scalar rest scalar.2 free.2]
end

end MojoGrimoire.Soundness
