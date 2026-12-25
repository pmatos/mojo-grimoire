import MojoGrimoireGen.Shrink
import MojoGrimoireGen.Checksum

/-!
Variants of a generated program that the model shows equivalent to it
(#504): programs whose outcome the model predicts to be the program's
own, so that the compiler must give both the same outcome too.

- Deletions, after equivalence modulo inputs (Le, Afshari and Su, PLDI
  2014): a step of the shrinker (`programShrinks`), a statement removed,
  a block statement replaced by one of its blocks, an expression made
  smaller, that leaves the outcome as it was. EMI deletes the statements
  that a run does not execute; here the model's run decides instead which
  changes leave the outcome alone, which takes in those statements and
  others whose effect never shows.
- Rewrites: two statements of a block swapped; an expression of a
  statement, or one of its operands, computed first into a temporary,
  `var mt = e`, which splits the expression; and a call of a function
  that returns nothing, made in `main`, replaced by its body in an
  `if True:` block, after its parameters are declared with their
  arguments. These move the last uses of values, and so their
  destruction, which targets the ownership pass of the compiler.

Every variant is defined (`defined`) and has the program's outcome. The
names a rewrite adds start with `m`, which no generated name does.
-/

namespace MojoGrimoireGen.Variants

open MojoGrimoire.Core MojoGrimoire.Interp

mutual
/-- The statements that `f` makes of a block nested in `s`, each with
`s` around it. -/
def stmtEdits (f : List Stmt → List (List Stmt)) : Stmt → List Stmt
  | .ifElse c a b =>
    (f a ++ blockEdits f a).map (.ifElse c · b) ++ (f b ++ blockEdits f b).map (.ifElse c a ·)
  | .whileLoop c body => (f body ++ blockEdits f body).map (.whileLoop c ·)
  | _ => []

/-- The blocks that `f` makes of a block nested in a statement of `b`,
each with the rest of `b` around it. -/
def blockEdits (f : List Stmt → List (List Stmt)) : List Stmt → List (List Stmt)
  | [] => []
  | s :: rest => (stmtEdits f s).map (· :: rest) ++ (blockEdits f rest).map (s :: ·)
end

/-- The programs that `f` makes of a block of a function of `prog`, its
body or a block nested in it. -/
def programEdits (f : List Stmt → List (List Stmt)) (prog : Program) : List Program :=
  (List.range prog.funs.length).flatMap fun i =>
    match prog.funs[i]? with
    | some fd => (f fd.body ++ blockEdits f fd.body).map fun b =>
        { prog with funs := prog.funs.set i { fd with body := b } }
    | none => []

/-- The block `b` with its `i`-th and `i + 1`-th statements swapped, for
each `i`. -/
def swaps (b : List Stmt) : List (List Stmt) :=
  (List.range (b.length - 1)).filterMap fun i =>
    match b[i]?, b[i + 1]? with
    | some s, some t => some ((b.set i t).set (i + 1) s)
    | _, _ => none

/-- Whether an expression is worth a temporary: neither a literal nor a
place. -/
def compound : Expr → Bool
  | .int _ | .num _ | .bool _ | .str _ | .place _ => false
  | _ => true

/-- The expression `e` and its operands, each with how `e` is made from
it again. -/
def parts (e : Expr) : List (Expr × (Expr → Expr)) :=
  (e, id) :: match e with
    | .binary op a b => [(a, (.binary op · b)), (b, (.binary op a ·))]
    | .unary op a => [(a, .unary op)]
    | .call f args => (List.range args.length).filterMap fun i =>
        args[i]?.map fun a => match splitKeyword a with
          | (some x, e) => (e, fun e' => .call f (args.set i (keywordArg x e')))
          | _ => (a, fun a' => .call f (args.set i a'))
    | .method p m args => (List.range args.length).filterMap fun i =>
        args[i]?.map fun a => (a, fun a' => .method p m (args.set i a'))
    | _ => []

/-- The expressions of a statement, each with how the statement is made
from it again. -/
def stmtExprs : Stmt → List (Expr × (Expr → Stmt))
  | .decl x t (some e) => [(e, fun e' => .decl x t (some e'))]
  | .assign p e => [(e, .assign p)]
  | .expr e => [(e, .expr)]
  | .discard e => [(e, .discard)]
  | .print args => (List.range args.length).filterMap fun i =>
      args[i]?.map fun a => (a, fun a' => .print (args.set i a'))
  | _ => []

/-- The statement `s` with one of its expressions, or an operand of one,
computed first into the temporary `mt`. -/
def withTemp (s : Stmt) : List (List Stmt) :=
  (stmtExprs s).flatMap fun (e, back) =>
    ((parts e).filter (compound ·.1)).map fun (sub, rebuild) =>
      [.decl "mt" .unknown (some sub), back (rebuild (.place (.var "mt")))]

/-- The block `b` with one of its statements given a temporary. -/
def temps (b : List Stmt) : List (List Stmt) :=
  (List.range b.length).flatMap fun i =>
    match b[i]? with
    | some s => (withTemp s).map fun ss => b.take i ++ ss ++ b.drop (i + 1)
    | none => []

/-- The body of the function `fd` in place of a call of it with the
arguments `args`, made in `main`: each parameter declared with its
argument, and the accumulator `h`, which `main` declares, passed as
itself. Only a function that takes no `mut` or `ref` parameter but `h` is
inlined, and one that returns a value only where the call discards it and its
one `return` ends it, as `_ = e`. -/
def inlined (fd : FunDecl) (args : List Expr) (discarded : Bool) : Option Stmt := do
  guard (fd.params.length == args.length)
  let body ← match fd.body.getLast? with
    | some (.ret (some e)) => if discarded then some (fd.body.dropLast ++ [Stmt.discard e]) else none
    | _ => if discarded then none else some fd.body
  let named := args.map splitKeyword
  let given := fd.params.zipIdx.filterMap fun (p, i) =>
    ((named.find? (·.1 == some p.name)).map (·.2) <|> args[i]?).map (p, ·)
  let binds := given.map fun (p, a) =>
    if p.name == accName then (a matches .place (.var "h"), [])
    else (p.conv == Conv.read || p.conv == Conv.owned, [Stmt.decl p.name p.ty (some a)])
  guard (binds.all (·.1))
  some (.ifElse (.bool true) (binds.flatMap (·.2) ++ body) [])

/-- The bodies of `main` with one call of a function inlined. -/
def inlines (prog : Program) (b : List Stmt) : List (List Stmt) :=
  (List.range b.length).filterMap fun i =>
    let call? : Option (Name × List Expr × Bool) := match (b[i]? : Option Stmt) with
      | some (Stmt.expr (Expr.call f args)) => some (f, args, false)
      | some (Stmt.discard (Expr.call f args)) => some (f, args, true)
      | _ => none
    call?.bind fun (f, args, discarded) =>
      (prog.funs.find? (·.name == f)).bind fun fd =>
        (inlined fd args discarded).map fun s => b.set i s

/-- The candidates of each kind of variant of `prog`. -/
def candidates (prog : Program) : List (String × List Program) :=
  let mainOnly (f : List Stmt → List (List Stmt)) : List Program :=
    (List.range prog.funs.length).flatMap fun i =>
      match prog.funs[i]? with
      | some fd => if fd.name != "main" then [] else
          (f fd.body ++ blockEdits f fd.body).map fun b =>
            { prog with funs := prog.funs.set i { fd with body := b } }
      | none => []
  [("drop", programShrinks prog), ("swap", programEdits swaps prog),
   ("temp", programEdits temps prog), ("inline", mainOnly (inlines prog))]

/-- The first `k` of `ps` that are defined with the outcome `o`. -/
def firstSame (o : Outcome) (k : Nat) : List Program → List Program
  | [] => []
  | p :: ps => match k with
    | 0 => []
    | k + 1 => if defined p == some o then p :: firstSame o k ps else firstSame o (k + 1) ps

/-- Up to `k` variants of each kind of `prog`, each with its kind, when
`prog` is defined. -/
def variants (prog : Program) (k : Nat := 2) : List (String × Program) :=
  match defined prog with
  | none => []
  | some o => (candidates prog).flatMap fun (kind, ps) => (firstSame o k ps).map (kind, ·)

end MojoGrimoireGen.Variants
