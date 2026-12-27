import MojoGrimoire.Elab.Late

/-!
The elements of an `Int` that Mojo reads late (#1582). `Int` is
`SIMD[DType.int, 1]`, whose `__getitem__` and `__setitem__` make `n[i]` a
subscript read late wherever it is an operand of an operation: an argument
of a call, of a method or of a fieldwise initializer, an argument of
`print`, an operand of a binary operator other than `and` and `or`, and an
element of a literal. Its base and the calls in its
index are evaluated in their turn; its getter reads the base and the
places in the index once every operand of the operation is evaluated, in
operand order among the other subscripts read late and the literals.

The index of such an element is an argument of its getter, so an element of
an `Int` in it is read late too. Passed `mut`, it is read late into a
temporary, which the call stores back once it is done, reading the index
again (`MojoGrimoire.Interp.Pending.mutLate`). Elsewhere `n[i]` is read
where it stands: under a unary operator or `and` and `or`, in the index of
another place, as the target of an assignment or the value that a
subscript assignment assigns, as the whole value of a statement, and as an
element of a literal built in its turn (`Ctx.standing`).

Elaboration marks each element read late (`markLate`) before it names the
temporaries of a statement, so that the subscripts read late among the
operands of an operation are all known by their form.
-/

namespace MojoGrimoire.Elab

open MojoGrimoire.Core MojoGrimoire.Check

/-- Whether each argument of a call of `f` is an operand read late when it
is an element of an `Int`: each one that a parameter takes, as the standard
library's `range` takes its bounds, and each value that `String` writes among others. Another callee with no signature reads
none so. -/
def callMarks (prog : Program) (f : Name) (args : List Expr) : List Bool :=
  if f == "String" && (findCallee prog f).isNone && args.length > 1 then args.map fun _ => true else (callParams prog f).map fun _ => true

/-- `callMarks` for a call of the method `m` with `n` arguments on the
receiver `p`. -/
def methodMarks (prog : Program) (env : TyEnv) (p : Place) (m : Name) (n : Nat) : List Bool :=
  ((methodSigOn prog env p m n).map (·.params)).getD [] |>.map fun _ => true

/-- Which arguments of a call of `f` stand: the literal that a subscript
assignment assigns, which is built where it stands. -/
def callStanding (f : Name) (args : List Expr) : List Bool :=
  if setterCallee f then args.map standingLiteral else []

mutual
/-- Marks the elements of an `Int` read late in `e`, itself one when `late`
says that it is an operand read late; the index of one is its getter's
argument, so an element of an `Int` there is read late too. A literal that
stands, `standing`, reads its elements in their turn, and builds those that
are literals in their turn too, and so is the value that a subscript
assignment assigns. -/
def markExpr (prog : Program) (env : TyEnv) (late standing : Bool) : Expr → Expr
  | .place (.index q i) =>
    let q' := markPlace prog env q
    let elem := late && (placeTyOf prog env q).any (·.isNum)
    let i' := markExpr prog env elem false i
    if elem then markLate q' i' else .place (.index q' i')
  | .place p => .place (markPlace prog env p)
  | .transfer p => .transfer (markPlace prog env p)
  | .copy p => .copy (markPlace prog env p)
  | .call f args =>
    let ms := callMarks prog f args
    .call f (markArgs prog env (if setterCallee f then ms.take (args.length - 1) else ms)
      (callStanding f args) args)
  | .method p m args =>
    .method (markPlace prog env p) m (markArgs prog env (methodMarks prog env p m args.length) [] args)
  | .callValue t c args =>
    .callValue t (markExpr prog env false false c)
      (markArgs prog env ((valueParams t).map fun _ => true) [] args)
  | .binary op a b =>
    let late := op != .and && op != .or
    .binary op (markExpr prog env late false a) (markExpr prog env late false b)
  | .unary op a => .unary op (markExpr prog env false false a)
  | .list t es =>
    if standing then .list t (markArgs prog env [] (es.map isWrittenLiteral) es)
    else .list t (markArgs prog env (es.map fun _ => !t.isNum || late) [] es)
  | .listInit u es => .listInit u (markArgs prog env [] [] es)
  | .withDrops e pre early post => .withDrops (markExpr prog env late standing e) pre early post
  | .temp x e => .temp x (markExpr prog env late standing e)
  | e@(.int _) | e@(.num _) | e@(.bool _) | e@(.str _) | e@(.funRef _) => e

/-- Marks the elements of an `Int` read late in the indices of `p`. -/
def markPlace (prog : Program) (env : TyEnv) : Place → Place
  | .var x => .var x
  | .field p f => .field (markPlace prog env p) f
  | .transferred p => .transferred (markPlace prog env p)
  | .deref x e => .deref x (markExpr prog env false false e)
  | .index p i => .index (markPlace prog env p) (markExpr prog env false false i)

/-- Marks the elements of an `Int` read late in the operands `es`, each read
late or standing as `ms` and `ss` say. -/
def markArgs (prog : Program) (env : TyEnv) (ms ss : List Bool) : List Expr → List Expr
  | [] => []
  | e :: es => markExpr prog env (ms.headD false) (ss.headD false) e :: markArgs prog env ms.tail ss.tail es
end

/-- Marks the value `e` of a declaration, an assignment or a `return`. -/
def markValue (prog : Program) (env : TyEnv) (e : Expr) : Expr :=
  markExpr prog env false (standingLiteral e) e

mutual
/-- Marks the elements of an `Int` read late in the statement `s`, in the
variables `env`. -/
def markStmt (prog : Program) (env : TyEnv) : Stmt → Stmt
  | .decl x t (some e) => .decl x t (some (markValue prog env e))
  | .refDecl x e => .refDecl x (markExpr prog env false false e)
  | .assign p e => .assign (markPlace prog env p) (markValue prog env e)
  | .expr e => .expr (markExpr prog env false false e)
  | .discard e => .discard (markExpr prog env false false e)
  | .print args => .print (markArgs prog env (args.map fun _ => true) [] args)
  | .ret (some e) => .ret (some (markValue prog env e))
  | .ifElse c a b => .ifElse (markExpr prog env false false c) (markBlock prog env a) (markBlock prog env b)
  | .whileLoop c body => .whileLoop (markExpr prog env false false c) (markBlock prog env body)
  | s@(.decl _ _ none) | s@(.ret none) | s@.pass | s@(.loopExit _) | s@(.drop _)
    | s@(.dropIfPresent _) => s

/-- Marks the elements of an `Int` read late in the block `b`, in the
variables `env`. -/
def markBlock (prog : Program) (env : TyEnv) : List Stmt → List Stmt
  | [] => []
  | s :: rest =>
    markStmt prog env s :: markBlock prog (scopeAfter prog { fieldwise := [], parts := [], aliases := [], binds := [], targets := [], kept := [] } env s).2 rest
end

end MojoGrimoire.Elab
