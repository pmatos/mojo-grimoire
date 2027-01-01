import MojoGrimoire.Core.Closure
import MojoGrimoire.Comptime.Scope
import MojoGrimoire.Parse.Patterns

/-!
The variables that a function inside another uses, and what it may do with
them (#937).

A default in a capture list captures the variables that the body uses, in the
order of their first use. A use inside a function in the body counts, and so
does one that does not run. A name that the body declares before is its own
(`tests/sweep/closures/README.md`).
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check

/-- The name `n` of a declaration inside the function around `sc`. In another
file than the main one it holds the number of that file, as the names of the
declarations around it do, so that its body too is looked at only where a call
reaches it (#1817). -/
def nameInFile (sc : Scope) (n : Name) : M Name := do
  let mark := (← get).source.mark
  let around := match sc.names.lookup "Self" with
    | some (.type (.struct s)) => s
    | _ => sc.within.name
  if !ofOtherFile mark around then return n
  let number := ((around.splitOn mark).drop 1).findSome? fun s =>
    (String.ofList (s.toList.takeWhile (·.isDigit))).toNat?
  pure (n ++ mark ++ toString (number.getD 0))

/-- The names of the parameters, those in brackets too, of the head whose expressions are `es`, and
those that its capture list names. -/
def headNames (es : List Expr) : List Name × List Name :=
  match NestedHead.ofExprs? es with
  | none => ([], [])
  | some h => (h.ownNames, (h.captures.getD []).filterMap fun c => match c.target with
    | some (.place (.var x)) => some x
    | _ => none)

/-- The names that a call of `f` binds in what follows it when it is the clause
`for` of a comprehension, whose target is `bound`. -/
def clauseNames (f : Name) (bound : Expr) : List Name :=
  match loopBinding? f with
  | some b => let (x, parts) := Parse.loopTarget b bound; x :: Parse.boundIn parts
  | none => []

mutual
/-- The names in the place that are not of `own`, in the order of the text. -/
def placeUses (own : List Name) : Place → List Name
  | .var x => if own.contains x then [] else [x]
  | .field p _ | .transferred p => placeUses own p
  | .index p i => placeUses own p ++ exprUses own i
  | .deref _ e => exprUses own e

/-- The names in the expression that are not of `own`, in the order of the
text. -/
def exprUses (own : List Name) : Expr → List Name
  | .int _ | .num _ | .bool _ | .str _ | .funRef _ => []
  | .place p | .transfer p | .copy p => placeUses own p
  | .call "$lambda" (body :: head) =>
    let (params, captured) := headNames head
    captured.filter (!own.contains ·) ++ exprUses (params ++ own) body
  | .call "$if" [c, a, b] => exprUses own c ++ exprUses own a ++ exprUses own b
  | .call f [bound, source, rest] =>
    if (loopBinding? f).isSome then exprUses own source ++ exprUses (clauseNames f bound ++ own) rest
    else (if own.contains f then [] else [f]) ++ exprUses own bound ++ exprUses own source ++ exprUses own rest
  | .call f args => (if own.contains f then [] else [f]) ++ usesIn own args
  | .method p _ args => placeUses own p ++ usesIn own args
  | .unary _ a | .temp _ a | .withDrops a .. => exprUses own a
  | .binary _ a b => exprUses own a ++ exprUses own b
  | .list _ es | .listInit _ es => usesIn own es
  | .callValue _ c args => exprUses own c ++ usesIn own args

/-- The names in the expressions that are not of `own`. -/
def usesIn (own : List Name) : List Expr → List Name
  | [] => []
  | e :: es => exprUses own e ++ usesIn own es
end

mutual
/-- The names in the statement that are not of `own`, and the names that are
of the function after it. -/
def stmtUses (own : List Name) : Stmt → List Name × List Name
  | .decl x _ e => ((e.map (exprUses own)).getD [], x :: own)
  | .refDecl x e => (exprUses own e, x :: own)
  | .assign p e => (exprUses own e ++ placeUses own p, own)
  | .expr e | .discard e => (exprUses own e, own)
  | .print es => (usesIn own es, own)
  | .ret e => ((e.map (exprUses own)).getD [], own)
  | .ifElse (.call "$def" head) body _ =>
    let (params, captured) := headNames head
    let name := match head with
      | .str f :: _ => [f]
      | _ => []
    (captured.filter (!own.contains ·) ++ blockUses (params ++ own) body, name ++ own)
  | .ifElse c a b => (exprUses own c ++ blockUses own a ++ blockUses own b, own)
  | .whileLoop c body => (exprUses own c ++ blockUses own body, own)
  | .pass | .loopExit _ | .drop _ | .dropIfPresent _ => ([], own)

/-- The names in the statements of a block that are not of `own`. -/
def blockUses (own : List Name) : List Stmt → List Name
  | [] => []
  | s :: ss =>
    let (xs, own) := stmtUses own s
    xs ++ blockUses own ss
end

/-- What may be done with a variable where a closure captures it: `owned` it can
be changed and moved, `changing` only changed, and `fixed` only read. -/
inductive Hold where
  | owned
  | changing
  | fixed
  deriving DecidableEq

/-- The last statement that binds the name `x` among those before a statement,
which stand around it in `ss`: of each block the last one goes on. For a loop
it comes with how the variable is bound, and whether the loop is over a
range. -/
def bindingOf (x : Name) : Nat → List Stmt → Option (Stmt × Option LoopBinding × Bool)
  | 0, _ => none
  | n + 1, ss =>
    let inner := match ss.getLast? with
      | some (.ifElse _ a []) => bindingOf x n a
      | some (.ifElse _ [.pass] b) => bindingOf x n b
      | some (.ifElse _ a b) => bindingOf x n b <|> bindingOf x n a
      | some (.whileLoop (.call f source) (s@(.decl y ..) :: body)) =>
        bindingOf x n body <|>
          if y == x then some (s, loopBinding? f, source matches [.call "range" _]) else none
      | some (.whileLoop _ body) => bindingOf x n body
      | _ => none
    inner <|> (ss.reverse.find? fun
      | .decl y .. | .refDecl y _ => y == x
      | _ => false).map (·, none, false)

/-- What may be done with the place `p` in the function `fd` of the program
`prog`, before whose current statement the statements `before` stand. -/
def holdOf (prog : Program) (fd : FunDecl) (before : List Stmt) : Nat → Place → Hold
  | 0, _ => .owned
  | n + 1, p =>
    let down (h : Hold) : Hold := if h == .owned then .changing else h
    match p with
    | .field q _ | .index q _ | .transferred q => down (holdOf prog fd before n q)
    | .deref .. => .changing
    | .var x => match bindingOf x 1000 before with
      | some (.decl .., some .plain, false) => .fixed
      | some (.decl .., some .ref, _) => .changing
      | some (.refDecl _ (.place q), _) => down (holdOf prog fd before n q)
      | some (.refDecl _ (.call g _), _) =>
        -- What a call returns a reference to can be changed as its parameter can.
        let fixed := (findFun prog g).any fun gd => gd.params.any fun p =>
          gd.originNames.contains p.name && p.conv == .read
        if fixed then .fixed else .changing
      | some (.refDecl .., _) => .changing
      | some _ => .owned
      | none => match fd.params.find? (·.name == x) with
        | some a => match a.conv with
          | .read | .ref => if a.isCalledClosure then .changing else .fixed
          | _ => if a.name == "self" && a.conv == .mutable then .changing else .owned
        | none => .owned

/-- The place that `p` is, where a variable that `ref` declared stands for the
place that it refers to: `before` are the statements before the current one. -/
def referredPlace (before : List Stmt) : Nat → Place → Place
  | 0, p => p
  | n + 1, p => match p with
    | .field q k => .field (referredPlace before n q) k
    | .var x => match bindingOf x 1000 before with
      | some (.refDecl _ (.place q), _) => referredPlace before n q
      | _ => p
    | p => p

/-- What the closures refer to that a value of the type `t` holds: their
structs. The fields of a closure are not looked at, since what those refer to
is its own too. -/
def closuresIn (out : Program) (closures : List (Name × List Referred)) (written : Ty → Ty) : Nat → Ty → List Name
  | 0, _ => []
  | n + 1, t => match t with
    | .struct s =>
      if (closures.lookup s).isSome then [s] else
      match findStruct out s with
      | some sd => sd.fields.flatMap (closuresIn out closures written n ·.2)
      | none => match written t with
        | .fn ps _ _ => ps.toList.flatMap (closuresIn out closures written n ·.2.2)
        | _ => []
    | .list u | .array u _ | .listIter u _ => closuresIn out closures written n u
    | _ => []

end MojoGrimoire.Comptime
