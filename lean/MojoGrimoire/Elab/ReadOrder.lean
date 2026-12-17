import MojoGrimoire.Elab.Dying

/-!
The order in which the fields of a dying parameter die (#842).

Fields of one parameter that die at one operation die in the order that
the operation reads them, the first read first (`readBlock`); fields that
die where no operation reads them, at the start of the body or of a
branch, or after a loop, die in the order of the struct's fields.
The origins of one returned reference are read together, in an order of
their own (`originOrder`, #1001). An
assignment to a target passed in registers has an order of its own
(`assignOps`, #1538).
-/

namespace MojoGrimoire.Elab

open MojoGrimoire.Core MojoGrimoire.Check

/-- The scope for ordering drops. The slots and types are the same ones
that identify the origins of a reference during liveness analysis. -/
structure Reads where
  dying : List Name
  prog : Program
  slots : Slots
  env : TyEnv

/-- The operand that binds a reference, without the drops added around
it. The signature of that operand gives the type of the reference. -/
def boundOperand : Expr → Expr
  | .withDrops e _ _ _ => boundOperand e
  | e => e

/-- The slots and types in scope after the statement `s`. -/
def Reads.bind (xs : Reads) (s : Stmt) : Reads :=
  let s := match s with
    | .refDecl x e => .refDecl x (boundOperand e)
    | _ => s
  let (sl, env) := scopeAfter xs.prog xs.slots xs.env s
  { xs with slots := sl, env }

/-- A step from a place to a part of it that another parameter, a local
variable or a returned reference can name. An element of an array is none. -/
inductive OriginStep where
  | element | field (name : Name)

/-- The steps that lead to the place `p`, the last one first. -/
def originSteps (xs : Reads) : Place → List OriginStep
  | .var _ | .deref .. => []
  | .field p f => .field f :: originSteps xs p
  | .index p _ =>
    if (placeTyOf xs.prog xs.env p) matches some (.array ..) then originSteps xs p
    else .element :: originSteps xs p
  | .transferred p => originSteps xs p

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

/-- The places read through one reference, in the order of its origins
(#1001, #1538). Only fields of the same parameter compete. -/
def originOrder (xs : Reads) (ps : List Place) : List Place :=
  match ps with
  | [] | [_] => ps
  | _ =>
    let sorted := (ps.map fun p => (p, originSteps xs p)).mergeSort fun (_, a) (_, b) =>
      (compareOrigins a b).isLE
    sorted.map (·.1)

/-- The places the operand `e` reads where it is. A place or a returned
reference reads its origins together. A nested operation that produces
a value reads its operands at that operation alone. -/
def operandReads (xs : Reads) : Expr → List Place
  | .transfer p | .copy p => originOrder xs (expandPlace xs.slots p)
  | .withDrops e _ _ _ => operandReads xs e
  | e => originOrder xs (refPlaces xs.prog xs.slots xs.env e)

/-- The places that the index `e` reads where it is. -/
def lateReads (xs : Reads) : Expr → List Place
  | .list .int [e] | .withDrops e .. => lateReads xs e
  | e => operandReads xs e

/-- The places that the operands `es` read where they are, in order. -/
def operandsReads (xs : Reads) (es : List Expr) : List Place :=
  es.flatMap (operandReads xs)

mutual
/-- What the indices in the place `p` read, in order: an index that is a
place, or a reference that a call returns, after the indices in it. -/
def indexReads (xs : Reads) : Place → List Place
  | .var _ | .deref .. => []
  | .field p _ | .transferred p => indexReads xs p
  | .index p i => indexReads xs p ++ valueIndexReads xs i ++ lateReads xs i

/-- What the indices in the place that the value `e` reads, if it is one,
read. -/
def valueIndexReads (xs : Reads) : Expr → List Place
  | .place p => indexReads xs p
  | .list .int [e] | .withDrops e .. => valueIndexReads xs e
  | _ => []
end

/-- The operands of the operation at the top of `e`, or `e` itself. -/
def operandsOf : Expr → List Expr
  | .withDrops e _ _ _ => operandsOf e
  | .call _ args | .list _ args | .listInit _ args => args
  | .callValue _ c args => c :: args
  | .method p m args => if receiverEvaluated p m then .place p :: args else args
  | .unary _ a => [a]
  | .binary _ a b => [a, b]
  | e => [e]

/-- What the operation at the top of `e` reads, in turns: the indices in its
operands, as these are evaluated, and then each operand where it is
(`operandReads`). -/
def opTurns (xs : Reads) (e : Expr) : List (List Place) :=
  let es := operandsOf e
  es.map (valueIndexReads xs) ++ es.map (operandReads xs)

/-- The places that the operation at the top of `e` reads, in order. -/
def opPlaces (xs : Reads) (e : Expr) : List Place := (opTurns xs e).flatten

/-- The places read in `turns`, in order, a field that several turns read
where the last one reads it. -/
def lastTurns (turns : List (List Place)) : List Place :=
  let field := fun r => ((splitPlace r).1, (splitPlace r).2.head?)
  turns.foldr (fun turn later => turn.filter (fun r => !(later.map field).contains (field r)) ++ later) []

/-- The places that the operation at the top of `e` has read once it has
loaded its operands, in order: each operand that it takes by value is a turn
of its own, and what a reference that it returns points into is the last. -/
def loadedPlaces (xs : Reads) (e : Expr) : List Place :=
  lastTurns (opTurns xs e ++ [operandReads xs e])

/-- What the indices of the target `p` read before the value is there, and
what each one reads after it, the outermost first: an index into an `Int` is
an argument of the setter, which takes it late. -/
def targetIndexReads (xs : Reads) : Place → List Place × List (List Place)
  | .var _ | .deref .. => ([], [])
  | .field p _ | .transferred p => targetIndexReads xs p
  | .index p i =>
    let (early, late) := targetIndexReads xs p
    let early := early ++ valueIndexReads xs i
    if placeTyOf xs.prog xs.env p == some .int then (early, lateReads xs i :: late)
    else (early ++ lateReads xs i, late)

/-- The places that the assignment `p = e` reads, in order. For a target
passed in registers these are, in turn:

1. what the indices of the target read, except an index into an `Int`,
2. what the operation of `e` uses (`opTurns`),
3. what the outermost index into an `Int` reads, if the target has one
   (`targetIndexReads`),
4. what the store reads of `e`, which is a place or what a returned reference
   points into,
5. what the other indices into an `Int` read, from the outside in, and
6. the target.

A field read in several of these turns counts in the last (#1538). -/
def assignOps (xs : Reads) (p : Place) (e : Expr) : List Place :=
  if !(placeTyOf xs.prog xs.env p).any (byValueIn xs.prog) then opPlaces xs e else
  let (early, late) := targetIndexReads xs p
  lastTurns (early :: opTurns xs e ++
    late.take 1 ++ operandReads xs e :: late.drop 1 ++ [originOrder xs (expandPlace xs.slots p)])

/-- The places that the operation at the top of the statement `s` reads,
in order. -/
def stmtOps (xs : Reads) : Stmt → List Place
  | .print args => operandsReads xs args
  | .assign p e => assignOps xs p e
  | .decl _ _ (some e) | .refDecl _ e | .expr e | .discard e => opPlaces xs e
  | _ => []

/-- Where the places `ops` first read the slot `q`: past them when they do
not read it. -/
def readRank (ops : List Place) (q : Place) : Nat := ops.findIdx (placeOverlaps · q)

/-- Whether `p` and `q` are fields of one parameter among `xs`. -/
def sameDying (xs : List Name) : Option Place → Option Place → Bool
  | some p, some q => xs.contains (splitPlace p).1 && (splitPlace p).1 == (splitPlace q).1
  | _, _ => false

/-- Inserts `a` at the front of `as`, sorted, past the fields of its
parameter that the places `ops` read first; `key` gives the slot of each. -/
def insertRead {α : Type} (xs : List Name) (ops : List Place) (key : α → Option Place) (a : α) :
    List α → List α
  | [] => [a]
  | b :: bs =>
    if sameDying xs (key a) (key b) && readRank ops ((key b).getD (.var "")) < readRank ops ((key a).getD (.var ""))
    then b :: insertRead xs ops key a bs else a :: b :: bs

/-- The slots `ds` with the fields of each parameter among `xs` in the
order that the places `ops` read them, the others where they are. -/
def readOrder (xs : List Name) (ops ds : List Place) : List Place :=
  ds.foldr (insertRead xs ops some) []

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
  | .call f args => .call f (readExprs xs args)
  | .funRef f => .funRef f
  | .callValue t c args => .callValue t (readExpr xs c) (readExprs xs args)
  | .method p m args => .method (readPlace xs p) m (readExprs xs args)
  | .unary op a => .unary op (readExpr xs a)
  | .binary op a b => .binary op (readExpr xs a) (readExpr xs b)
  | .list t es => .list t (readExprs xs es)
  | .listInit u es => .listInit u (readExprs xs es)
  | .withDrops e pre early post =>
    let ops := opPlaces xs e
    .withDrops (readExpr xs e) (readOrder xs.dying (loadedPlaces xs e) pre) (readOrder xs.dying ops early)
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
def readBlock (xs : Reads) (ops : List Place) : List Stmt → List Stmt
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
  | cons b bs => simp [insertRead, readRank]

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
