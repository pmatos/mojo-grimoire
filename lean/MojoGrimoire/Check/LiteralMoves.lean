import MojoGrimoire.Check.SplitParts

/-!
What a list literal among the arguments of a call moves (#1594).

Every argument of a call is evaluated first, and then its list literals are built, in the order of the
parameters. What they move is gone then. A variable, a field or a reference passed beside them is read only
by the call itself, so `f([b^], b)` and `f(b.n, [b^])` read `b` after its move, while `f([b^], g(b))` does not.
Within one literal each value moves in the same step, so `[b^, b^]` moves one place twice.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core MojoGrimoire.Elab

/-- What a body says of its names: their types, and what those that a `ref` declares are bound to. -/
structure BodyNames where
  types : TyEnv
  refs : List (Name × Expr)

mutual
/-- The references that the statement `s` declares, at any depth, each with what it is bound to. -/
def boundRefs : Stmt → List (Name × Expr)
  | .refDecl x e => [(x, e)]
  | .ifElse _ a b => blockRefs a ++ blockRefs b
  | .whileLoop _ b => blockRefs b
  | _ => []

/-- `boundRefs` for the statements of the block `b`. -/
def blockRefs : List Stmt → List (Name × Expr)
  | [] => []
  | s :: b => boundRefs s ++ blockRefs b
end

mutual
/-- The places that the argument `e` leaves to the call to read: `e` itself, or what the call of a
function or a method that returns a reference was passed. -/
def leftToRead (prog : Program) (env : TyEnv) : Expr → List Place
  | .place p | .transfer p => p :: heldRead prog env p
  | .withDrops e .. => leftToRead prog env e
  | .call f args => if (findCallee prog f).any (·.origin.isSome) then listLeftToRead prog env args else []
  | .method p m args => if Elab.returnsRef prog env (.method p m args) then p :: heldRead prog env p else []
  | _ => []

/-- `leftToRead` for each of the expressions `es`. -/
def listLeftToRead (prog : Program) (env : TyEnv) : List Expr → List Place
  | [] => []
  | e :: es => leftToRead prog env e ++ listLeftToRead prog env es

/-- `leftToRead` for the call that gives the reference that the place `p` starts with. -/
def heldRead (prog : Program) (env : TyEnv) : Place → List Place
  | .var _ => []
  | .field p _ | .transferred p | .index p _ => heldRead prog env p
  | .deref _ e => leftToRead prog env e
end

/-- The places `ps`, and those that the references among them are bound to. -/
def throughRefs (prog : Program) (names : BodyNames) (ps : List Place) : List Place :=
  ps ++ ps.flatMap fun p => ((names.refs.lookup (splitPlace p).1).map (leftToRead prog names.types)).getD []

mutual
/-- The places that the literal `e` reads as it is built, at any depth. -/
def literalReads (prog : Program) (env : TyEnv) : Expr → List Place
  | .list _ es => literalListReads prog env es
  | .withDrops e .. | .temp _ e => literalReads prog env e
  | e => leftToRead prog env e

/-- `literalReads` for each of the expressions `es`. -/
def literalListReads (prog : Program) (env : TyEnv) : List Expr → List Place
  | [] => []
  | e :: es => literalReads prog env e ++ literalListReads prog env es
end

/-- Whether `e` is a list literal of a known type. -/
def typedLiteral : Expr → Bool
  | .list .unknown _ => false
  | .list .. => true
  | .withDrops e .. | .temp _ e => typedLiteral e
  | _ => false

/-- The first of the places `ps` that a place of `moved` overlaps. -/
def readAfter (moved ps : List Place) : Option CheckError :=
  (ps.find? fun p => moved.any (overlaps · p)).map .uninitializedUse

/-- The error of a call that passes `args`, each with whether its parameter copies it, once its literals are
built (`literalReads`): the literals and these copies are made in turn, and all else is read last. -/
def movedArgument (prog : Program) (names : BodyNames) (args : List (Bool × Expr)) : Option CheckError :=
  if (builtMovesList (args.map (·.2))).isEmpty then none else go [] [] args
where
  /-- `throughRefs` for the names of the body. -/
  through := throughRefs prog names
  /-- The error of the arguments that remain, after the moves `moved`. The call reads `late` last. -/
  go (moved late : List Place) : List (Bool × Expr) → Option CheckError
    | [] => readAfter moved late
    | (copied, a) :: rest =>
      if typedLiteral a then readAfter moved (through (literalReads prog names.types a)) <|> go (moved ++ builtMoves a) late rest
      else if copied then readAfter moved (through (leftToRead prog names.types a)) <|> go moved late rest
      else go moved (late ++ through (leftToRead prog names.types a)) rest

/-- The first place that `ps` holds twice, or together with a part of it. -/
def movedTwice : List Place → Option CheckError
  | [] => none
  | p :: ps => if ps.any (overlaps · p) then some (.argumentExclusivity p) else movedTwice ps

/-- Whether an argument for the parameter `prm` is copied in its turn: one that the callee owns, of a type
that is not used by value. -/
def copiedInTurn (prog : Program) (prm : Param) : Bool :=
  prm.conv == .owned && !byValueIn prog prm.ty

/-- The arguments `args` of the call `e`, each with whether it is copied in its turn: a transfer is not. -/
def withCopies (prog : Program) (names : BodyNames) (e : Expr) (args : List Expr) : List (Bool × Expr) :=
  let copied := ((refCallee prog names.types e).map (·.1.params.map (copiedInTurn prog))).getD []
  ((copied ++ args.map fun _ => false).zip args).map fun (c, a) => (c && !(a matches .transfer _), a)

/-- The names of the calls that evaluate only some of their arguments. -/
def choosing : List Name := ["$if", "$when"]

mutual
/-- The first error in `e` of a call (`movedArgument`) or of a literal (`movedTwice`), whose elements are
made in turn as arguments are, those inside its operands first. -/
def literalClash (prog : Program) (names : BodyNames) (e : Expr) : Option CheckError :=
  match e with
  | .call f args => literalClashes prog names args <|>
      if choosing.contains f then none else movedArgument prog names (withCopies prog names e args)
  | .method p _ args => clashAt prog names p <|> literalClashes prog names args <|>
      movedArgument prog names (withCopies prog names e args) <|>
      readAfter (builtMovesList args) (match p with | .transferred q => [q] | .deref .. => [] | _ => [p])
  | .callValue _ c args => literalClash prog names c <|> literalClashes prog names args <|>
      movedArgument prog names (args.map (false, ·))
  | .binary _ a b => literalClash prog names a <|> literalClash prog names b <|>
      movedArgument prog names [(false, a), (false, b)]
  | .unary _ a | .withDrops a .. | .temp _ a => literalClash prog names a
  | .list t es => literalClashes prog names es <|>
      if t == .unknown then none else movedTwice (literalTransfers es) <|> movedArgument prog names (es.map (true, ·))
  | .listInit _ es => literalClashes prog names es
  | .place p | .transfer p | .copy p => clashAt prog names p
  | .int _ | .num _ | .bool _ | .str _ | .funRef _ => none

/-- `literalClash` for each of the expressions `es`. -/
def literalClashes (prog : Program) (names : BodyNames) : List Expr → Option CheckError
  | [] => none
  | e :: es => literalClash prog names e <|> literalClashes prog names es

/-- `literalClash` for the expressions in the place `p`. -/
def clashAt (prog : Program) (names : BodyNames) : Place → Option CheckError
  | .var _ => none
  | .field p _ | .transferred p => clashAt prog names p
  | .index p i => clashAt prog names p <|> literalClash prog names i
  | .deref _ e => literalClash prog names e
end

mutual
/-- `literalClash` for the expressions of the statement `s`. -/
def clashStmt (prog : Program) (names : BodyNames) : Stmt → Option CheckError
  | .decl _ _ (some e) | .refDecl _ e | .ret (some e) | .expr e | .discard e => literalClash prog names e
  | .assign p e => clashAt prog names p <|> literalClash prog names e
  | .print es => literalClashes prog names es
  | .ifElse c a b => literalClash prog names c <|> clashBlock prog names a <|> clashBlock prog names b
  | .whileLoop c b => literalClash prog names c <|> clashBlock prog names b
  | _ => none

/-- `literalClash` for the statements of the block `b`. -/
def clashBlock (prog : Program) (names : BodyNames) : List Stmt → Option CheckError
  | [] => none
  | s :: b => clashStmt prog names s <|> clashBlock prog names b
end

/-- Rejects a body where a literal moves what its call, or the literal itself, still needs
(`literalClash`), one of the bodies named by `read`. -/
def checkLiteralMoves (prog : Program) (read : Name → Bool := fun _ => true) : Except Rejection Unit :=
  for (w, fd) in sourceBodies prog do
    if read w then
      let names := ⟨fd.params.map (fun p => (p.name, p.ty)) ++ declaredTypes fd.body, blockRefs fd.body⟩
      if let some e := clashBlock prog names fd.body then throw ⟨w, e⟩

/-- Runs `check`, the flow checks of `prog`. In the body where they find a value left in part, a place that
a literal moves too early comes first. -/
def withLiteralMoves (prog : Program) (check : Except Rejection Unit) : Except Rejection Unit := do
  if let .error r := check then
    if r.error matches .partiallyDestroyed _ then checkLiteralMoves prog (· == r.decl)
  check
  checkLiteralMoves prog

end MojoGrimoire.Check
