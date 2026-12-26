import MojoGrimoire.Check.MayRaise
import MojoGrimoire.Elab.OperandMoves
import MojoGrimoire.Elab.UnreadCopies

/-!
Moves that are not made (#1594, `tests/sweep/silent-moves/README.md`).

`var y = x`, where `x` moves at its last use, gives `y` the value where it is:
no move initializer runs, when `y` is only another name for the value up to
its own last use. That holds when

* every use of `y` takes or reads the whole of it: a copy, a move at its last
  use, or an argument that a parameter borrows or owns. Reading a part of `y`,
  changing it, assigning it again, `y^`, a `ref` to it, printing it, and a
  call that returns a reference into it are other uses;
* what runs from there to the last use of `y` runs in a line: no branch, no
  loop, no call that may raise, none that returns a reference, such as an
  element of a list or a tuple, and no use of a `ref` variable;
* `x`, or the variable of which it is a field, is not named again before then; and
* the value is not one that a loop over a container gave its variable, nor a
  whole copy of the element that the loop names (`loudBlock`).

The walk goes over what elaboration gives in the order of evaluation and stops
at the end of `y`, so it reads no more than the statements that `y` lives for.
-/

namespace MojoGrimoire.Elab

open MojoGrimoire.Core MojoGrimoire.Check

/-- What the walk from `var y = x` has met: nothing against a silent move yet, with
what leaves the line behind it if `broken`; or a use that needs the move. -/
inductive Line where
  | going (broken : Bool)
  | failed
  deriving DecidableEq

/-- The walk after `y` is used, whole. -/
def Line.used : Line → Line
  | .going false => .going false
  | _ => .failed

/-- The walk after what leaves the line, if `c`. -/
def Line.breaks (l : Line) (c : Bool) : Line :=
  match l with
  | .going b => .going (b || c)
  | .failed => .failed

/-- Whether a parameter that takes its argument so reads or takes the whole of it. -/
def takesWhole (c : Conv) : Bool := c matches .read | .owned | .deinit

/-- Whether `e` is the variable `y`, read, copied or moved out at its last use. -/
def isWhole (y : Name) : Expr → Bool
  | .place (.var x) | .copy (.var x) | .withDrops (.place (.var x)) .. => x == y
  | _ => false

/-- The walk `l` after an operation takes or reads its operands `es`, once all of them are
there; `whole` says for which it is the whole value, whose place no reference keeps. -/
def Line.takes (y : Name) (l : Line) : List Bool → List Expr → Line
  | _, [] => l
  | whole, e :: es =>
    Line.takes y (if isWhole y e then (if whole.headD false then l.used else .failed) else l) whole.tail es

mutual
/-- The walk `l` through the place `p`, which an operation uses other than whole. -/
def linePlace (prog : Program) (env : TyEnv) (y : Name) (l : Line) : Place → Line
  | .var x => if x == y then .failed else l.breaks (isRefVariable env x)
  | .field p f => (linePlace prog env y l p).breaks (isTupleElement p f)
  | .transferred p => linePlace prog env y l p
  | .index p i => (lineExpr prog env y (linePlace prog env y l p) i).breaks true
  | .deref _ e => lineExpr prog env y l e

/-- The walk `l` through the expression `e`, whose value is taken or read whole. -/
def lineExpr (prog : Program) (env : TyEnv) (y : Name) (l : Line) : Expr → Line
  | .place (.var x) | .copy (.var x) => if x == y then l.used else l.breaks (isRefVariable env x)
  | .place p | .transfer p | .copy p => linePlace prog env y l p
  | .call f es =>
    let sig := (callSig prog f).toOption
    let refers := givesReference sig
    let ps := (callParams prog f).map fun prm => takesWhole prm.conv && !standsForPack prm.name && !refers
    ((lineArgs prog env y l es).takes y ps es).breaks (refers || callRaises prog f)
  | .method p m es =>
    let sig := methodSigOn prog env p m es.length
    let refers := givesReference sig
    let whole := m == "copy" || sig.any fun sig => sig.self.any (takesWhole ·.conv)
    let l := if p == .var y then l else linePlace prog env y l p
    let ps := (sig.map (·.params)).getD [] |>.map fun prm => takesWhole prm.conv && !standsForPack prm.name && !refers
    ((lineArgs prog env y l es).takes y ((whole && !refers) :: ps) (.place p :: es)).breaks (refers || methodRaisesAt prog env p m es)
  | .callValue t c es =>
    let raises := match t with | .fn .. => t.callRaises | _ => true
    ((lineArgs prog env y (lineExpr prog env y l c) es).takes y ((valueParams t).map (takesWhole ·.conv)) es).breaks raises
  | .list _ es | .listInit _ es => (lineArgs prog env y l es).takes y (es.map fun _ => true) es
  | .unary op a => (lineExpr prog env y l a).breaks ((operatorSig prog env (unaryMethod op) a).any (·.raises))
  | .binary op a b =>
    let l := (lineExpr prog env y l a).breaks (op matches .and | .or)
    (lineExpr prog env y l b).breaks ((operatorSig prog env (binaryMethod op) a).any (·.raises))
  | .temp _ a | .withDrops a _ _ _ => lineExpr prog env y l a
  | .int _ | .num _ | .bool _ | .str _ | .funRef _ => l

/-- The walk `l` through the operands `es`, before the operation takes or reads those that
are `y` itself (`Line.takes`). -/
def lineArgs (prog : Program) (env : TyEnv) (y : Name) (l : Line) : List Expr → Line
  | [] => l
  | e :: es => lineArgs prog env y (if isWhole y e then l else lineExpr prog env y l e) es
end

mutual
/-- Whether `e` ends the variable `y`: it moves there, or dies in or after it. -/
def endsIn (y : Name) : Expr → Bool
  | .withDrops e pre early post =>
    (pre ++ early ++ post).any (fun p => p == .var y || p == .transferred (.var y)) || endsIn y e
  | .call _ es | .method _ _ es | .list _ es | .listInit _ es => endsAmong y es
  | .callValue _ c es => endsIn y c || endsAmong y es
  | .temp _ a | .unary _ a => endsIn y a
  | .binary _ a b => endsIn y a || endsIn y b
  | _ => false

/-- Whether one of `es` ends the variable `y`. -/
def endsAmong (y : Name) : List Expr → Bool
  | [] => false
  | e :: es => endsIn y e || endsAmong y es
end

mutual
/-- Whether the statement `s` names the variable `y`, other than to destroy it. -/
def namesStmt (y : Name) : Stmt → Bool
  | .decl _ _ (some e) | .refDecl _ e | .expr e | .discard e | .ret (some e) => exprMentions y e != 0
  | .assign p e => placeMentions y p + exprMentions y e != 0
  | .print es => exprsMentions y es != 0
  | .ifElse c a b => exprMentions y c != 0 || namesBlock y a || namesBlock y b
  | .whileLoop c body => exprMentions y c != 0 || namesBlock y body
  | .decl _ _ none | .ret none | .pass | .loopExit _ | .drop _ | .dropIfPresent _ => false

/-- Whether a statement of the block `b` names the variable `y`. -/
def namesBlock (y : Name) : List Stmt → Bool
  | [] => false
  | s :: rest => namesStmt y s || namesBlock y rest
end

mutual
/-- The walk `l` through the statement `s`, and whether `y` ends there. What a
branch or a loop runs is out of the line. `x` is the variable or field that `y` stands for. -/
def lineStmt (prog : Program) (env : TyEnv) (x : Place) (y : Name) (l : Line) : Stmt → Line × Bool
  | .decl _ _ (some e) => (lineExpr prog env y l e, endsIn y e)
  | .assign p e =>
    let l := if p matches .var _ then l else linePlace prog env y l p
    (if p == .var y then .failed else (lineExpr prog env y l e).breaks (overlaps p x), endsIn y e)
  | .refDecl _ (.place p) => ((linePlace prog env y l p).breaks (placeMeets x p), false)
  | .discard (.place p) => (linePlace prog env y l p, false)
  | .refDecl _ e | .discard e | .expr e => (lineExpr prog env y l e, endsIn y e)
  | .print es => ((lineArgs prog env y l es).takes y [] es, endsAmong y es)
  | .ifElse c a b =>
    let l := (lineExpr prog env y l c).breaks true
    (lineBlock prog env x y (lineBlock prog env x y l a) b, endsIn y c)
  | .whileLoop c body => (lineBlock prog env x y (lineExpr prog env y (l.breaks true) c) body, false)
  | .ret (some e) => (lineExpr prog env y l e, true)
  | .drop p | .dropIfPresent p => (l, p == .var y)
  | .decl _ _ none | .pass | .ret none | .loopExit _ => (l, false)

/-- The walk `l` through the statements `b`, up to the end of `y`, after which
nothing may assign it again. When `x` is a field, a use of what holds it breaks the line too. -/
def lineBlock (prog : Program) (env : TyEnv) (x : Place) (y : Name) (l : Line) (b : List Stmt) : Line :=
  match b with
  | [] => l
  | s :: rest =>
    let (l, ends) := lineStmt prog env x y (l.breaks (!(x matches .var _) && namesStmt (rootOf x) s)) s
    if l == .failed || ends && fillsBlock y rest then .failed else if ends then l else
      lineBlock prog (match s with | .decl z t _ => (z, t) :: env | .refDecl z e => bindsRef prog env z e | _ => env) x y l rest
end

/-- Whether the move of the variable or field `p` into the variable `y`, before the
statements `rest`, is not made. -/
def silentMove (prog : Program) (env : TyEnv) (p : Place) (y : Name) (rest : List Stmt) : Bool :=
  declaresInit prog false && !isTempName y && lineBlock prog env p y (.going false) rest != .failed

/-- What moves out in `e`, the value of a declaration or the only assignment of a
variable: `x` at its last use, by itself or in `T(copy=x)`. -/
def movesOut? : Expr → Option Place
  | .call f [e] => if isCopyMaker f then e.moved? else none
  | e => e.moved?

/-- The move `e` (`movesOut?`) of `p`, marked as one that is not made. -/
def silence (e : Expr) (p : Place) : Expr :=
  match e with
  | .call f es => .withDrops (.call f es) [] [p] []
  | _ => silentOf p

/-- The first statements of `rest`, up to the one that gives the variable `y`, declared
with no value, its only value: that one with a move that is not made left out. -/
def silenceLate (prog : Program) (env : TyEnv) (y : Name) : List Stmt → List Stmt
  | .assign (.var z) e :: rest =>
    if z == y then match movesOut? e with
      | some p => .assign (.var z) (if silentMove prog env p y rest then silence e p else e) :: rest
      | none => .assign (.var z) e :: rest
    else .assign (.var z) e :: silenceLate prog env y rest
  | .decl z t e :: rest => .decl z t e :: silenceLate prog ((z, t) :: env) y rest
  | s :: rest => if fillsStmt y s then s :: rest else s :: silenceLate prog env y rest
  | [] => []

/-- The variable that `e` takes or copies the whole value of. -/
def wholeOf? : Expr → Option Name
  | .place (.var x) => some x
  | .withDrops e _ _ _ => wholeOf? e
  | _ => none

/-- The expression that `e` puts places that die around. -/
def withinDrops : Expr → Expr
  | .withDrops e _ _ _ => e
  | e => e

mutual
/-- The statement `s` with each move out of one of the variables `xs` made
(`loudBlock`). -/
def loudStmt (xs : List Name) : Stmt → Stmt
  | .decl y t (some e) => .decl y t (some (if e.silent?.any (xs.contains <| rootOf ·) then withinDrops e else e))
  | .ifElse c a b => .ifElse c (loudBlock xs a) (loudBlock xs b)
  | .whileLoop c body => .whileLoop c (loudBlock xs body)
  | s => s

/-- The block `b` with each move out of one of the variables `xs` made, and out of the
variables that take their whole values: `xs` are the names of the elements of a loop. -/
def loudBlock (xs : List Name) : List Stmt → List Stmt
  | [] => []
  | s :: rest =>
    let xs := match s with
      | .decl y _ (some e) => if (wholeOf? e).any xs.contains then y :: xs else xs
      | _ => xs
    loudStmt xs s :: loudBlock xs rest
end

/-- Whether `e` gives the element that a loop over a container has come to. -/
def visitsElement : Expr → Bool
  | .withDrops e _ _ _ => visitsElement e
  | .method _ m _ => m == "$element" || m == "$takeFirst"
  | .place (.index _ (.call f _)) => f == rangeNext
  | _ => false

/-- The variable of a loop that the statement `s` gives an element (`visitsElement`). -/
def visited? : Stmt → Option Name
  | .decl x _ (some e) | .refDecl x e | .assign (.var x) e => if visitsElement e then some x else none
  | _ => none

/-- Leaving out the drops around an expression leaves what erasing them all leaves. -/
theorem stripExpr_withinDrops (e : Expr) : stripExpr (withinDrops e) = stripExpr e := by
  cases e <;> rfl

mutual
/-- Making moves that were left out changes nothing that erasing the drops leaves. -/
theorem stripStmt_loudStmt (xs : List Name) (s : Stmt) : stripStmt (loudStmt xs s) = stripStmt s := by
  match s with
  | .decl y t (some e) =>
    have h (c : Bool) : stripExpr (if c then withinDrops e else e) = stripExpr e := by
      cases c <;> simp [stripExpr_withinDrops]
    simp only [loudStmt, stripStmt, Option.map_some, h]
  | .ifElse c a b => simp only [loudStmt, stripStmt, stripBlock_loudBlock xs a, stripBlock_loudBlock xs b]
  | .whileLoop c body => simp only [loudStmt, stripStmt, stripBlock_loudBlock xs body]
  | .decl _ _ none | .refDecl .. | .assign .. | .expr _ | .discard _ | .print _ | .ret _ | .pass | .loopExit _ | .drop _
  | .dropIfPresent _ => rfl

/-- So it is for a block. -/
theorem stripBlock_loudBlock (xs : List Name) (b : List Stmt) : stripBlock (loudBlock xs b) = stripBlock b := by
  match b with
  | [] => rfl
  | s :: rest =>
    simp only [loudBlock, stripBlock]
    rw [stripStmt_loudStmt, stripBlock_loudBlock]
end

/-- A move that is not made erases to what the move does. -/
theorem stripExpr_silence {e : Expr} {p : Place} (h : movesOut? e = some p) :
    stripExpr (silence e p) = stripExpr e := by
  unfold silence
  split
  · simp [stripExpr]
  · rename_i hne
    unfold movesOut? at h
    split at h
    · exact absurd rfl (hne _ _)
    · unfold Expr.moved? at h
      split at h
      · split at h <;> cases h
        simp [silentOf, movedOf, stripExpr]
      · cases h

/-- Leaving out the move of a late value changes nothing that erasing the drops leaves. -/
theorem stripBlock_silenceLate (prog : Program) (env : TyEnv) (y : Name) (rest : List Stmt) :
    stripBlock (silenceLate prog env y rest) = stripBlock rest := by
  induction rest generalizing env with
  | nil => rfl
  | cons s rest ih =>
    unfold silenceLate
    split
    · rename_i h
      cases h
      split
      · split
        · rename_i hp
          split
          · simp [stripBlock, stripStmt, stripExpr_silence hp]
          · rfl
        · rfl
      · simp [stripBlock, ih]
    · rename_i h
      cases h
      simp [stripBlock, ih]
    · rename_i h
      cases h
      split
      · rfl
      · simp [stripBlock, ih]
    · rename_i h
      cases h

end MojoGrimoire.Elab
