import MojoGrimoire.Parse.InferStmt
import MojoGrimoire.Check.Reach

/-!
The errors that a statement can raise (#1918).

What a statement or a block can raise is every `raise` and every call that
raises and is written in it, each with its own type, in the order of the text.
Those in the body of a `try` with handlers do not count, since a handler takes
each of them or the program is rejected, and neither do those in a branch that
a literal condition rules out. Code after a `raise` or in a loop that never
runs counts. All of this reads statements as inference leaves them, where each
call of a method by an operator is one by name.

An error of one type becomes one of another by a conversion that the other
type declares with `@implicit`, and one that can be written becomes an `Error`
with its text (`convertedError?`).
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The type of the errors of the function `fd`, as a list. -/
def errorsOf (prog : Program) (fd : FunDecl) : List Ty :=
  if fd.raises then [raisedTy prog fd] else []

/-- The errors that a call of `f` with the operands `args` raises itself. -/
def callErrors (prog : Program) (env : TyEnv) (f : Name) (args : List Expr) : List Ty :=
  if f == raiseCallee then [errorTy prog] else
  if f == mayRaiseCall then operandTypes args else
  if f == throwCall then
    args.filterMap fun | .transfer (.var x) | .place (.var x) => env.lookup x | _ => none
  else
  match calleeStruct prog f, findCallee prog f, stringOp f with
  | some sd, _, _ => (sd.init.map (errorsOf prog)).getD []
  | none, some fd, _ => errorsOf prog fd
  | none, none, some .toInt => [errorTy prog]
  | none, none, some (.format _) => if stringLiteralCall f then [] else [errorTy prog]
  | none, none, _ => if f == "next" then [stopTy prog] else []

/-- The errors that a call of the method `m` on a value of the type `t` raises
itself. -/
def methodErrors (prog : Program) (t : Option Ty) (m : Name) : List Ty :=
  match t with
  | some (.struct s) =>
    if (rangeType? (.struct s)).isSome then if m == "__next__" then [stopTy prog] else [] else
    (((findStruct prog s).bind (findMethod · m)).map (errorsOf prog)).getD []
  | some (.list _) => if listMethodName m == "index" then [errorTy prog] else []
  | some (.listIter ..) => if m == "swap_elements" then [errorTy prog] else []
  | _ => []

mutual
/-- The errors that evaluating `e` can raise. -/
def exprErrors (prog : Program) (env : TyEnv) : Expr → List Ty
  | .call f args => listErrors prog env args ++ callErrors prog env f args
  | .method p m args =>
    placeErrors prog env p ++ listErrors prog env args ++ methodErrors prog (env.placeTy prog p) m
  | .callValue t c args => exprErrors prog env c ++ listErrors prog env args ++
      (if t.callRaises then [match t with | .fn ps .. => ps.raised.getD (errorTy prog) | _ => errorTy prog] else [])
  | .unary _ a | .withDrops a _ _ _ | .temp _ a => exprErrors prog env a
  | .binary _ a b => exprErrors prog env a ++ exprErrors prog env b
  | .list _ es | .listInit _ es => listErrors prog env es
  | .place p | .transfer p | .copy p => placeErrors prog env p
  | .funRef _ | .int _ | .num _ | .bool _ | .str _ => []

/-- The errors that evaluating the operands `es` can raise. -/
def listErrors (prog : Program) (env : TyEnv) : List Expr → List Ty
  | [] => []
  | e :: es => exprErrors prog env e ++ listErrors prog env es

/-- The errors that reaching the place `p` can raise. -/
def placeErrors (prog : Program) (env : TyEnv) : Place → List Ty
  | .var _ => []
  | .field b _ | .transferred b => placeErrors prog env b
  | .index b i => placeErrors prog env b ++ exprErrors prog env i
  | .deref _ e => exprErrors prog env e
end

mutual
/-- The errors that the statement `s` can raise. -/
def stmtErrors (prog : Program) (env : TyEnv) : Stmt → List Ty
  | .decl _ _ e | .ret e => (e.map (exprErrors prog env)).getD []
  | .refDecl _ e | .expr e | .discard e => exprErrors prog env e
  | .assign p e => exprErrors prog env e ++ placeErrors prog env p
  | .print es => listErrors prog env es
  | .ifElse c a b =>
    if c == .call "$try" [] then
      (match a with
        | [.ifElse (.call "$success" []) _ more] | [.ifElse (.call "$leaving" []) _ more] => blockErrors prog env more
        | _ => []) ++ blockErrors prog env b
    else exprErrors prog env c ++ (if canTake c true then blockErrors prog env a else []) ++
      (if canTake c false then blockErrors prog env b else [])
  | .whileLoop c b => exprErrors prog env c ++ blockErrors prog env b
  | .pass | .loopExit _ | .drop _ | .dropIfPresent _ => []

/-- The errors that the statements of a block can raise, where each reads the
types of what those before it declare. -/
def blockErrors (prog : Program) (env : TyEnv) : List Stmt → List Ty
  | [] => []
  | s :: rest =>
    let env' := match s with
      | .decl x t _ => env.push x t
      | .refDecl .. => (inferSimpleStmt prog .unknown env s).2
      | _ => env
    stmtErrors prog env s ++ blockErrors prog env' rest
end

/-- The types `ts` in their order, each once. -/
def distinctTypes (ts : List Ty) : List Ty :=
  (ts.foldl (fun seen t => if seen.contains t then seen else t :: seen) []).reverse

/-- The error at the place `p`, of the type `t`, as one of the type `u`, if it
is one or converts to it. -/
def convertedError? (prog : Program) (t u : Ty) (p : Place) : Option Expr :=
  if t == u then some (.transfer p) else (converted? prog u (.transfer p, some t)).map (·.1)

/-- Whether an error of the type `t` is one of the type `u` or converts to it. -/
def errorFits (prog : Program) (t u : Ty) : Bool :=
  (convertedError? prog t u (.var "$error")).isSome

/-- The one type of the errors of the types `t` and then `ts` in the handler
for the rest: in the order of the text, the type that the other converts to, and
`Error` when each converts to the other or neither does. When one of the two
cannot be written either, they are the two types with nothing in common. -/
def commonError (prog : Program) (t : Ty) : List Ty → Except (Ty × Ty) Ty
  | [] => .ok t
  | u :: us =>
    if t == u then commonError prog t us else
    match errorFits prog t u, errorFits prog u t with
    | true, false => commonError prog u us
    | false, true => commonError prog t us
    | _, _ =>
      if printable prog t && printable prog u then commonError prog (errorTy prog) us else .error (t, u)

/-- The one type of the errors of the types `ts`, to which each of them must
convert (`commonError`), and `Error` for none. -/
def restError (prog : Program) : List Ty → Except (Ty × Ty) Ty
  | [] => .ok (errorTy prog)
  | t :: ts => do
    let u ← commonError prog t ts
    match (t :: ts).find? fun t => !errorFits prog t u with
    | some t => .error (t, u)
    | none => .ok u

/-- The function that makes an error of the type `u` from one of the type `t`
as it leaves a function that raises `u` (`convertName`), if there is one. -/
def conversionDecl? (prog : Program) (t u : Ty) : Option FunDecl := do
  let e ← convertedError? prog t u (.var "e")
  return ⟨convertName t u, [⟨.owned, "e", t⟩], u, [.ret (some e)], none, false⟩

/-- The functions that convert the errors which leave the function `fd`, as
inferred, to the type that it raises. -/
def leavingConversions (prog : Program) (fd : FunDecl) : List FunDecl :=
  if !fd.raises then [] else
  let u := raisedTy prog fd
  let env : TyEnv := { vars := fd.params.map fun p => (p.name, p.ty), resolved := [] }
  ((distinctTypes (blockErrors prog env fd.body)).filter (· != u)).filterMap (conversionDecl? prog · u)

/-- The program `prog`, as inferred, with the functions that convert errors as
they leave its functions, initializers and methods, each once. -/
def withConversions (prog : Program) : Program :=
  let funs := prog.structs.flatMap (fun sd => sd.init.toList ++ sd.methods) ++ prog.funs
  let made := (funs.flatMap (leavingConversions prog)).foldl
    (fun ds d => if ds.any (·.name == d.name) then ds else ds ++ [d]) []
  { prog with
    funs := prog.funs ++ made
    order := if prog.order.isEmpty then [] else
      prog.order ++ (List.range made.length).map (Decl.func <| prog.funs.length + ·) }

/-- Whether the error that the operand `e` of a `raise` makes depends on the type that is
expected of it (#1918): a literal of a list, a set or a dictionary, or a comprehension. -/
def takesErrorType : Expr → Bool
  | .list .unknown _ => true
  | .call f _ => f == compCall || f == dictCall || f == setCall
  | _ => false

end MojoGrimoire.Parse
