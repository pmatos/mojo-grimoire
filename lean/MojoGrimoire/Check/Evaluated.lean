import MojoGrimoire.Check.Decorators
import MojoGrimoire.Check.OperatorNames
import MojoGrimoire.Check.Operators
import MojoGrimoire.Check.Pass
import MojoGrimoire.Check.PointerPlaces

/-!
Functions that the compiler evaluates itself, `@always_inline("builtin")`
(#1819, `tests/sweep/builtin-inline/README.md`).

Such a function takes and gives values that fit in registers, and its body is
one chain of statements without a branch: variables, assignments and a
`return`, of literals of integers and of `Bool`, the operators that a processor
has, conditional expressions, and calls of functions of the same kind. Any other
form is an error of the function, found at the end of its body whether or not the
function is called. It runs like any other function.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- What is known in the body of an evaluated function: the program, and the types
of the parameters and of the variables so far. -/
structure Evaluated where
  prog : Program
  vars : List (Name × Ty)

/-- Whether the body at the place `w` is one of an evaluated function. -/
def isEvaluated (prog : Program) (w : Name) : Bool :=
  (bodyDecorators prog w).any (·.level? == some .builtin)

/-- Whether a value of the type `t` fits in registers, as every parameter, result
and variable of an evaluated function must. -/
def evaluatedType (prog : Program) (t : Ty) : Bool :=
  keptByTransfer prog t || t matches .str _ | .noneType

/-- The type of the expression `e`, if its form tells it. -/
def Evaluated.typeOf (v : Evaluated) : Expr → Option Ty
  | .unary (.cast t) _ => some (.num t)
  | .unary .not _ | .unary .truth _ => some .bool
  | .unary _ a => v.typeOf a
  | .binary op a b =>
    if op matches .lt | .le | .gt | .ge | .eq | .ne | .and | .or then some .bool
    else if intLiteral a then v.typeOf b else v.typeOf a
  | e => exprTyAt v.prog (fun x => (v.vars.lookup x).map fun t => ⟨t, .parts [], .reading⟩) e

/-- Whether an operand of the type `t` lets the operator that calls the method `m`
be evaluated: that of a struct when its method is. -/
def Evaluated.operates (v : Evaluated) (t : Option Ty) (m : Name) : Bool :=
  match t with
  | some (.struct s) => isEvaluated v.prog (methodCallee s m)
  | _ => true

/-- Whether `f` is a function that holds the checks of compile-time code
(`MojoGrimoire.Comptime.declareCheck`), whose call says only when they are due. -/
def holdsChecks (prog : Program) (f : Name) : Bool :=
  f.startsWith "checks__v" || isImportedCheck prog.mark f

/-- Whether `body` is that of a declaration that stands for one checked elsewhere. -/
def signatureOnly (body : List Stmt) : Bool :=
  body matches [.whileLoop (.bool true) [.pass]] | [.whileLoop (.bool true) []]

/-- Whether `f` is a function on vectors for an operator that a processor has. -/
def steadyVectorOp (f : Name) : Bool :=
  f.startsWith vectorPrefix && !["__floordiv__", "__mod__", "__pow__"].contains (((f.drop vectorPrefix.length).toString.splitOn "$").headD "")

mutual
/-- Whether the place `p` is a variable, what a call that can be evaluated gives, or a
field of one. -/
def Evaluated.place (v : Evaluated) : Place → Bool
  | .var _ => true
  | .field p _ | .transferred p => v.place p
  | .deref _ e => v.expr e
  | .index .. => false

/-- Whether the compiler can evaluate the expression `e` itself. -/
def Evaluated.expr (v : Evaluated) : Expr → Bool
  | .int _ | .num _ | .bool _ => true
  | .place p => v.place p
  | .unary (.cast t) a => v.expr a && (intLiteral a || v.typeOf a == some (.num t))
  | .unary .truth _ => false
  | .unary _ a | .withDrops a .. | .temp _ a => v.expr a
  | .binary op a b =>
    v.expr a && v.expr b && v.operates (v.typeOf a) (binaryMethod op) &&
      match op with
      | .floorDiv | .mod | .pow => intLiteral a && intLiteral b
      | .div => v.typeOf a != some .int || v.typeOf b != some .int
      | _ => true
  | .call f es => v.exprs es && (f == noneCall || f == machineIndexName || f == indexValueName ||
      (((numberCall? f).bind (indexFunction? ·.1)).any evaluatedOperations.contains) || (pickArg? f).isSome || steadyVectorOp f || holdsChecks v.prog f ||
      -- A parameter whose value is not known stands as a call.
      (findFun v.prog f).any (signatureOnly ·.body) || (calleeBody v.prog f).any (isEvaluated v.prog))
  | .method p m es => v.place p && v.exprs es && match v.typeOf (.place p) with
    | some (.struct s) => isEvaluated v.prog (methodCallee s m)
    | _ => false
  | _ => false

/-- Whether the compiler can evaluate each of the expressions `es`. -/
def Evaluated.exprs (v : Evaluated) : List Expr → Bool
  | [] => true
  | e :: es => v.expr e && v.exprs es
end

/-- Whether the compiler can evaluate the statements of a body, up to its first
`return`. The ends of values that an elaborated body writes out count for nothing. An `if` stands for a conditional expression here: a written one has a mark
of its own (`unfitBody`). -/
def Evaluated.block (v : Evaluated) : List Stmt → Bool
  | [] => true
  | .pass :: rest | .drop _ :: rest | .dropIfPresent _ :: rest => v.block rest
  | .decl x t e :: rest =>
    evaluatedType v.prog t && e.all v.expr && Evaluated.block { v with vars := (x, t) :: v.vars } rest
  | .assign p e :: rest => v.place p && v.expr e && v.block rest
  -- A `_ = e` stands for the check of a constant: a written one has a mark too.
  | .expr e :: rest | .discard e :: rest => v.expr e && v.block rest
  -- What stands for the checks of the parameters in brackets.
  | .ifElse (.call "Bool" [.bool false]) _ [] :: rest => v.block rest
  | .ifElse c a b :: rest => v.expr c && v.block a && v.block b && v.block rest
  | .ret e :: _ => e.all v.expr
  | _ => false

mutual
/-- The bodies that the expression `e` calls, by their places. -/
def calledBodies (prog : Program) : Expr → List Name
  | .place p | .transfer p | .copy p => placeBodies prog p
  | .unary _ a => calledBodies prog a
  | .binary _ a b => calledBodies prog a ++ calledBodies prog b
  | .call f es => (calleeBody prog f).toList ++ listBodies prog es
  | .method p _ es => placeBodies prog p ++ listBodies prog es
  | _ => []

/-- The bodies that finding the place `p` calls. -/
def placeBodies (prog : Program) : Place → List Name
  | .var _ => []
  | .field p _ | .transferred p => placeBodies prog p
  | .index p e => placeBodies prog p ++ calledBodies prog e
  | .deref _ e => calledBodies prog e

/-- The bodies that the expressions `es` call. -/
def listBodies (prog : Program) : List Expr → List Name
  | [] => []
  | e :: es => calledBodies prog e ++ listBodies prog es
end

/-- The bodies that the statements of the body of an evaluated function call. -/
def blockBodies (prog : Program) : List Stmt → List Name
  | [] => []
  | .decl _ _ e :: rest | .ret e :: rest => e.elim [] (calledBodies prog) ++ blockBodies prog rest
  | .assign _ e :: rest | .expr e :: rest => calledBodies prog e ++ blockBodies prog rest
  | .ifElse c a b :: rest => calledBodies prog c ++ blockBodies prog a ++ blockBodies prog b ++ blockBodies prog rest
  | _ :: rest => blockBodies prog rest

/-- The bodies of the program that the compiler evaluates itself, by their places. -/
def evaluatedBodies (prog : Program) : List (Name × List Stmt) :=
  if prog.decorators.isEmpty then [] else
  let all := prog.funs.map (fun fd => (fd.name, fd.body)) ++ prog.structs.flatMap fun sd =>
    (sd.init.toList ++ sd.methods).map fun fd => (methodCallee sd.name fd.name, fd.body)
  all.filter fun (w, _) => isEvaluated prog w

/-- Whether `w` is among the bodies `ws`, or those that they call, and so on `n`
times. -/
def leadsTo (calls : Name → List Name) (w : Name) : Nat → List Name → Bool
  | 0, _ => false
  | n + 1, ws => ws.contains w || leadsTo calls w n (ws.flatMap calls).eraseDups

/-- Checks the function `fd`, whose body is at the place `w` and has been checked, if
the compiler is to evaluate it itself. It may not call itself, directly or through
others like it. `ends` says whether its end can be reached where a result is due. -/
def checkEvaluated (prog : Program) (w : Name) (fd : FunDecl) (ends : Bool) : Except CheckError Unit := do
  unless isEvaluated prog w && !signatureOnly fd.body do return
  let v : Evaluated := ⟨prog, fd.params.map fun p => (p.name, p.ty)⟩
  let taken := fd.params.all fun p => p.conv matches .read | .out && evaluatedType prog p.ty
  unless taken && evaluatedType prog fd.result && !fd.raises && !ends && v.block fd.body &&
      !(bodyDecorators prog w).contains unfitBody do
    throw (.invalidDecorator "always_inline")
  let bodies := evaluatedBodies prog
  let calls := fun x => ((bodies.lookup x).map (blockBodies prog)).getD []
  if leadsTo calls w (bodies.length + 1) (calls w) then throw (.inlinedRecursion (baseName w))

end MojoGrimoire.Check
