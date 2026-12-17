import MojoGrimoire.Elab.Dying
import MojoGrimoire.Elab.Late

/-!
The order in which the fields of a dying parameter die (#842).

Fields of one parameter that die at one operation die in the order that
the operation reads them, the first read first (`readBlock`); fields that
die where no operation reads them, at the start of the body or of a
branch, or after a loop, die in the order of the struct's fields.
The origins of one returned reference are read together, in an order of
their own (`originOrder`, #1001). An operation reads in turns (`opTurns`),
and so does an assignment (`assignOps`, #1538): a field dies in the last turn
that reads it (`lastRead`).
-/

namespace MojoGrimoire.Elab

open MojoGrimoire.Core MojoGrimoire.Check

/-- The scope for ordering drops. The slots and types are the same ones
that identify the origins of a reference during liveness analysis. `bound` is
what the bindings of the references in scope read, in turns, and `outer` what
the operations around an expression read. -/
structure Reads where
  dying : List Name
  prog : Program
  slots : Slots
  env : TyEnv
  bound : List (List Place) := []
  outer : List (List Place) := []

/-- How the compiler orders two origins, given their steps: a parameter comes
before an element of a list, and that before a field. Two of one kind compare
what they are parts of, and then their names. -/
def compareOrigins : List OriginStep → List OriginStep → Ordering
  | [], [] => .eq
  | [], _ => .lt
  | _, [] => .gt
  | .element :: a, .element :: b => compareOrigins a b
  | .element :: _, .field _ :: _ => .lt
  | .field _ :: _, .element :: _ => .gt
  | .field f :: a, .field g :: b => (compareOrigins a b).then (compare f g)

/-- The innermost place on the path `p` that exists. A part of a reference that
a call returned may have a name that its origin does not have (`Origin`). A
read of it can then be anywhere in the origin. -/
def knownPlace (prog : Program) (env : TyEnv) (p : Place) : Place :=
  if (placeTyOf prog env p).isSome then p else
  match p with
  | .field q _ | .index q _ | .transferred q => knownPlace prog env q
  | .var _ | .deref .. => p

/-- The places of the origins `os` of one reference, which are read together,
in their order (#1001, #1538). Only fields of the same parameter compete. -/
def originOrder (xs : Reads) (os : List Origin) : List Place :=
  let sorted := match os with
    | [] | [_] => os
    | _ => os.mergeSort fun a b => (compareOrigins a.steps b.steps).isLE
  sorted.map (knownPlace xs.prog xs.env ·.place)

/-- The places the operand `e` reads where it is. A place or a returned
reference reads its origins together. A nested operation that produces
a value reads its operands at that operation alone. -/
def operandReads (xs : Reads) : Expr → List Place
  | .transfer p | .copy p => originOrder xs (expandPlace xs.prog xs.slots xs.env p)
  | .withDrops e _ _ _ => operandReads xs e
  | e => originOrder xs (refPlaces xs.prog xs.slots xs.env e)

/-- The places that the operands `es` read where they are, in order. -/
def operandsReads (xs : Reads) (es : List Expr) : List Place :=
  es.flatMap (operandReads xs)

/-- Whether the operation at the top of `e` is `and` or `or`, whose operands
destroy what they read themselves. -/
def shortCircuits : Expr → Bool
  | .withDrops e _ _ _ => shortCircuits e
  | .binary op _ _ => op == .and || op == .or
  | _ => false

/-- The operands of the operation at the top of `e`, or `e` itself, in the
order in which they are loaded, each with whether it is passed by value. A
call makes its copies and builds its literals before it loads its plain
arguments (#1540). -/
def operandsOf (xs : Reads) : Expr → List (Expr × Bool)
  | .withDrops e _ _ _ => operandsOf xs e
  | .call f args =>
    let ps := ((callSig xs.prog f).toOption.map (·.params)).getD []
    loaded (callLoadOrder xs.prog f ps) (withModes args (callModes xs.prog f))
  | .list _ args => (literalOrder xs.prog args).map (·, true)
  | .listInit _ args => args.map (·, false)
  | .callValue t c args =>
    let es := withModes (c :: args) (valueModes xs.prog t)
    es.take 1 ++ loaded (.arguments (valueParams t) false) (es.drop 1)
  | .method p m args =>
    let modes := methodModes xs.prog xs.env p m args.length
    let es := withModes args modes.2
    let es := match (placeTyOf xs.prog xs.env p).bind fun t => (methodSig xs.prog t m args.length).toOption with
      | some sig => loaded (.arguments sig.params false) es
      | none => es
    (if receiverEvaluated p m then [(.place p, modes.1)] else []) ++ es
  | .unary _ a => [(a, true)]
  | .binary op a b =>
    let byValue := fun e => ((refSlots xs.prog xs.slots xs.env e).2.bind (seqCompare op)).isNone
    [(a, byValue a), (b, byValue b)]
  | e => [(e, true)]
where
  /-- The arguments `args`, passed by value as `modes` says. -/
  withModes (args : List Expr) (modes : List Bool) : List (Expr × Bool) :=
    args.zipIdx.map fun (a, i) => (a, modes.getD i false || a matches .list .int [_])
  /-- The arguments `es` in the steps of `order`. -/
  loaded (order : LoadOrder) (es : List (Expr × Bool)) : List (Expr × Bool) :=
    inLoadOrder xs.prog order (·.1) es

/-- What the operation at the top of `e` reads once its operands are
evaluated, in turns: each operand that it takes by value, as it loads them, and
those that it takes by reference, all at once. -/
def loadTurns (xs : Reads) (e : Expr) : List (List Place) :=
  let es := operandsOf xs e
  let isCopy := fun e => boundOperand e matches .copy _
  -- An explicit copy among the operands is made as they are evaluated.
  let loads := if isCopy e then es else es.filter (!isCopy ·.1)
  (loads.filter (·.2)).map (operandReads xs ·.1) ++ [(loads.filter (!·.2)).flatMap (operandReads xs ·.1)]

/-- The index `e` without what surrounds it. -/
def bareIndex : Expr → Expr
  | .list .int [e] | .withDrops e .. => bareIndex e
  | e => e

/-- What the index `e` reads once the indices in it are evaluated, in turns: the
place it is, the operands of the call that it is, and what a reference that this
call returns points into. -/
def lateTurns (xs : Reads) (e : Expr) : List (List Place) :=
  let e := bareIndex e
  (if isGetter xs.prog e then loadTurns xs e else []) ++ [operandReads xs e]

mutual
/-- What is read to find the place `p`, in turns: an index that is a place, or
a reference that a call returns, after the indices in it, and the operands of a
call that returns a reference to what holds `p`. -/
def indexReads (xs : Reads) : Place → List (List Place)
  | .var _ => []
  | .deref _ e => valueIndexReads xs e
  | .field p _ | .transferred p => indexReads xs p
  | .index p i => indexReads xs p ++ valueIndexReads xs i ++ [operandReads xs (bareIndex i)]

/-- What is read to evaluate the value `e`, before its own operation reads
it: the indices in a place, the place that an explicit copy copies, and the
operands of a call or an operator, after the indices in them. -/
def valueIndexReads (xs : Reads) : Expr → List (List Place)
  | .place p | .transfer p => indexReads xs p
  | .copy p => indexReads xs p ++ [originOrder xs (expandPlace xs.prog xs.slots xs.env p)]
  | .list .int [e] | .withDrops e .. => valueIndexReads xs e
  | .call f args => argIndexReads xs args ++ loadTurns xs (.call f args)
  | .callValue t c args =>
    valueIndexReads xs c ++ argIndexReads xs args ++ loadTurns xs (.callValue t c args)
  | .method p m args => indexReads xs p ++ argIndexReads xs args ++ loadTurns xs (.method p m args)
  | .unary op a => valueIndexReads xs a ++ loadTurns xs (.unary op a)
  | .binary op a b => valueIndexReads xs a ++ valueIndexReads xs b ++ loadTurns xs (.binary op a b)
  | _ => []

/-- What is read to evaluate each of the values `es`. -/
def argIndexReads (xs : Reads) : List Expr → List (List Place)
  | [] => []
  | e :: es => valueIndexReads xs e ++ argIndexReads xs es
end

/-- What the operation at the top of `e` reads, in turns: the indices in its
operands, as these are evaluated; each operand that it takes by value, as it
loads them; and those that it takes by reference, all at once. -/
def opTurns (xs : Reads) (e : Expr) : List (List Place) :=
  let es := operandsOf xs e
  let evaluated := if shortCircuits e then es.filter (·.1 matches .place _) else es
  evaluated.flatMap (valueIndexReads xs ·.1) ++ loadTurns xs e

/-- What binding a reference to `e` with `ref` reads, in turns. It reads
nothing through the reference: of a place, only what locates it. -/
def bindTurns (xs : Reads) (e : Expr) : List (List Place) :=
  match boundOperand e with
  | .place p => indexReads xs p
  | _ => opTurns xs e

/-- The scope after the statement `s`. -/
def Reads.bind (xs : Reads) (s : Stmt) : Reads :=
  let s := match s with
    | .refDecl x e => .refDecl x (boundOperand e)
    | _ => s
  let (sl, env) := scopeAfter xs.prog xs.slots xs.env s
  let bound := match s with
    | .refDecl _ e => xs.bound ++ bindTurns xs e
    | _ => xs.bound
  { xs with slots := sl, env, bound }

/-- The places that the operation at the top of `e` reads, in turns. What a
reference that it returns points into is read last, with its result. -/
def opPlaces (xs : Reads) (e : Expr) : List (List Place) := opTurns xs e ++ [operandReads xs e]

/-- What the indices of the target `p` read before the value is there, and
what each one reads after it, the outermost first: an index into an `Int` is
an argument of the setter, which takes it late. -/
def targetIndexReads (xs : Reads) : Place → List (List Place) × List (List (List Place))
  | .var _ => ([], [])
  | .deref _ e => (valueIndexReads xs e, [])
  | .field p _ | .transferred p => targetIndexReads xs p
  | .index p i =>
    let (early, late) := targetIndexReads xs p
    if placeTyOf xs.prog xs.env p == some .int then (early ++ valueIndexReads xs i, lateTurns xs i :: late)
    else (early ++ valueIndexReads xs i ++ [operandReads xs (bareIndex i)], late)

/-- The places that the assignment `p = e` reads, in turns:

1. what the indices of the target read, except an index into an `Int`,
2. what the operation of `e` uses (`opTurns`),
3. what the outermost index into an `Int` reads, if the target has one
   (`targetIndexReads`),
4. what the store reads of `e`, which is a place or what a returned reference
   points into,
5. what the other indices into an `Int` read, from the outside in, and
6. the target.

A value that is not passed in registers is built in the target by one call: one
that copies it takes what 4 reads and the target together, in that order, and
one that returns it takes the target after its arguments. -/
def assignOps (xs : Reads) (p : Place) (e : Expr) : List (List Place) :=
  let (early, late) := targetIndexReads xs p
  let source := operandReads xs e
  let target := originOrder xs (expandPlace xs.prog xs.slots xs.env p)
  let inRegisters := (placeTyOf xs.prog xs.env p).any fun t =>
    byValueIn xs.prog t || match t with
      | .struct n => (findStruct xs.prog n).any passedInRegisters
      | _ => false
  let used := opTurns xs e
  let built := !inRegisters && source.isEmpty
  if built then early ++ used.dropLast ++ [used.getLastD [] ++ target] else
  early ++ used ++
    if inRegisters then (late.take 1).flatten ++ source :: (late.drop 1).flatten ++ [target] else [source ++ target]

/-- The places that the operation at the top of the statement `s` reads,
in turns, after what the references in scope read when they were bound. -/
def stmtOps (xs : Reads) : Stmt → List (List Place)
  | .print args => xs.bound ++ [operandsReads xs args]
  | .assign p e => xs.bound ++ assignOps xs p e
  | .decl _ _ (some e) | .expr e | .discard e => xs.bound ++ opPlaces xs e
  | .refDecl _ e => xs.bound ++ bindTurns xs e
  | _ => []

/-- Where the turns `ops` read the slot `q`: at its first place in the last
turn that reads it (#1538). A read of a whole value reads each of its parts,
and one of a part reads no other part. -/
def lastRead : List (List Place) → Place → Option Nat
  | [], _ => none
  | turn :: later, q =>
    ((lastRead later q).map (turn.length + ·)).or (turn.findIdx? (placeOverlaps · q))

/-- Where the turns `ops` read the slot `q`, past them all when none does. -/
def readRank (ops : List (List Place)) (q : Place) : Nat :=
  (lastRead ops q).getD ops.flatten.length

/-- Whether `p` and `q` are fields of one parameter among `xs`. -/
def sameDying (xs : List Name) : Option Place → Option Place → Bool
  | some p, some q => xs.contains (splitPlace p).1 && (splitPlace p).1 == (splitPlace q).1
  | _, _ => false

/-- Inserts `a` at the front of `as`, sorted, past the fields of its
parameter that the turns `ops` read first; `key` gives the slot of each. -/
def insertRead {α : Type} (xs : List Name) (ops : List (List Place)) (key : α → Option Place) (a : α) :
    List α → List α
  | [] => [a]
  | b :: bs =>
    if sameDying xs (key a) (key b) && readRank ops ((key b).getD (.var "")) < readRank ops ((key a).getD (.var ""))
    then b :: insertRead xs ops key a bs else a :: b :: bs

/-- The slots `ds` with the fields of each parameter among `xs` in the
order that the turns `ops` read them, the others where they are. -/
def readOrder (xs : List Name) (ops : List (List Place)) (ds : List Place) : List Place :=
  ds.foldr (insertRead xs ops some) []

/-- The slots `pre` that `e` drops once it has loaded its operands, in the
order in which it reads them, as `ops`, after what the references in scope
read. A literal or a getter first releases the sources of the copies made
before it (`copyDrops`), which `ops` do not read: they come first, in the
order of the operations around it. The old value of an element that `e` is
built into dies last (`buildInPlace`). -/
def loadOrder (xs : Reads) (e : Expr) (ops : List (List Place)) (pre : List Place) : List Place :=
  let (replaced, pre) := pre.partition splitPlace.indexed
  if e matches .list .. || isGetter xs.prog e then
    let (released, own) := pre.span fun q => !ops.any (·.any (placeOverlaps · q))
    readOrder xs.dying (xs.bound ++ xs.outer) released ++ readOrder xs.dying (xs.bound ++ ops) own ++
      replaced
  else readOrder xs.dying (xs.bound ++ ops) pre ++ replaced

/-- The scope of the operands `es` of the operation `e`. Only a literal or a
getter among them needs what `e` reads (`loadOrder`). -/
def Reads.within (xs : Reads) (e : Expr) (es : List Expr) : Reads :=
  if es.any fun e => (boundOperand e matches .list ..) || isGetter xs.prog (boundOperand e)
  then { xs with outer := opPlaces xs e ++ xs.outer } else xs

/-- The slot that the statement `s` drops, if it drops one. -/
def dropOf : Stmt → Option Place
  | .drop p | .dropIfPresent p => some p
  | _ => none

mutual
/-- The place `p` with the drops in its indices in read order. -/
def readPlace (xs : Reads) : Place → Place
  | .var x => .var x
  | .field p f => .field (readPlace xs p) f
  | .index p i => .index (readPlace xs p) (readExpr xs i)
  | .transferred p => .transferred (readPlace xs p)
  | .deref x e => .deref x (readExpr xs e)

/-- The expression `e` with the fields of the parameters among `xs` that
each operation drops in the order that it reads them. -/
def readExpr (xs : Reads) : Expr → Expr
  | .place p => .place (readPlace xs p)
  | .transfer p => .transfer (readPlace xs p)
  | .copy p => .copy (readPlace xs p)
  | .call f args => .call f (readExprs (xs.within (.call f args) args) args)
  | .funRef f => .funRef f
  | .callValue t c args => .callValue t (readExpr xs c) (readExprs (xs.within (.callValue t c args) args) args)
  | .method p m args => .method (readPlace xs p) m (readExprs (xs.within (.method p m args) args) args)
  | .unary op a => .unary op (readExpr xs a)
  | .binary op a b => .binary op (readExpr xs a) (readExpr xs b)
  | .list t es => .list t (readExprs (xs.within (.list t es) es) es)
  | .listInit u es => .listInit u (readExprs xs es)
  | .withDrops e pre early post =>
    let ops := xs.bound ++ opPlaces xs e
    .withDrops (readExpr xs e) (loadOrder xs e (opPlaces xs e) pre) (readOrder xs.dying ops early)
      (readOrder xs.dying ops post)
  | .temp x v => .temp x (readExpr xs v)
  | .int k => .int k
  | .bool b => .bool b
  | .str t => .str t

/-- The expressions `es`, each with its drops in read order. -/
def readExprs (xs : Reads) : List Expr → List Expr
  | [] => []
  | e :: es => readExpr xs e :: readExprs xs es
end

mutual
/-- The statement `s` with the fields of the parameters among `xs` that
each operation in it drops in the order that it reads them. -/
def readStmt (xs : Reads) : Stmt → Stmt
  | .ifElse c a b => .ifElse (readExpr xs c) (readBlock xs [] a) (readBlock xs [] b)
  | .whileLoop c body => .whileLoop (readExpr xs c) (readBlock xs [] body)
  | .decl x t init => .decl x t (init.map (readExpr xs))
  | .refDecl x e => .refDecl x (readExpr xs e)
  | .assign p e => .assign (readPlace xs p) (readExpr xs e)
  | .expr e => .expr (readExpr xs e)
  | .discard e => .discard (readExpr xs e)
  | .print args => .print (readExprs xs args)
  | .ret value => .ret (value.map (readExpr xs))
  | s => s

/-- The block `b`, whose drops before its first statement die where `ops`
read them, with the fields of the parameters among `xs` that die at each
statement in the order that its operation reads them. -/
def readBlock (xs : Reads) (ops : List (List Place)) : List Stmt → List Stmt
  | [] => []
  | s :: rest =>
    match dropOf s with
    | some _ => insertRead xs.dying ops dropOf s (readBlock xs ops rest)
    | none => readStmt xs s :: readBlock (xs.bind s) (stmtOps xs s) rest
end

/-- Inserting after operands that read nothing keeps the order. -/
theorem insertRead_none {α : Type} (xs : List Name) (key : α → Option Place) (a : α) (l : List α) :
    insertRead xs [] key a l = a :: l := by
  cases l with
  | nil => rfl
  | cons b bs => simp [insertRead, readRank, lastRead]

/-- A block of drops and `pass` statements is in read order already. -/
theorem readBlock_plain (xs : Reads) (b : List Stmt)
    (plain : ∀ s ∈ b, s = .pass ∨ (dropOf s).isSome) : readBlock xs [] b = b := by
  induction b with
  | nil => simp [readBlock]
  | cons s rest ih =>
    have tail := ih (fun t h => plain t (List.mem_cons_of_mem _ h))
    rcases plain s List.mem_cons_self with rfl | hd
    · simp [readBlock, dropOf, readStmt, stmtOps, Reads.bind, scopeAfter, tail]
    · obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hd
      simp [readBlock, hq, tail, insertRead_none]

/-- Drops are in read order already at the start of a block. -/
theorem readBlock_drops (xs : Reads) (owned d : List Place) (ifPresent : Place → Bool) :
    readBlock xs [] (drops owned d ifPresent) = drops owned d ifPresent := by
  apply readBlock_plain
  intro s mem
  unfold drops at mem
  obtain ⟨q, -, rfl⟩ := List.mem_map.mp mem
  right; split <;> rfl

/-- Drops followed by `pass` statements are in read order already. -/
theorem readBlock_drops_passes (xs : Reads) (owned d : List Place) (ifPresent : Place → Bool) (n : Nat) :
    readBlock xs [] (drops owned d ifPresent ++ List.replicate n .pass) = drops owned d ifPresent ++ List.replicate n .pass := by
  apply readBlock_plain
  intro s mem
  rcases List.mem_append.mp mem with dropped | passed
  · unfold drops at dropped
    obtain ⟨q, -, rfl⟩ := List.mem_map.mp dropped
    right; split <;> rfl
  · exact .inl (List.eq_of_mem_replicate passed)

end MojoGrimoire.Elab
