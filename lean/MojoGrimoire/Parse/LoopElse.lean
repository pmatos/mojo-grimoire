import MojoGrimoire.Check.Exit
import MojoGrimoire.Core.Conditional
import MojoGrimoire.Parse.Shadows

/-!
The `else` block of a loop (#1819, `tests/sweep/loop-else/README.md`).

The block runs once, when the condition of the loop is false or its iterator
has nothing left, and not after a `break`. It stands outside the loop: a
`break` in it leaves the loop around, and it sees no name of the body. The
parser gives `while c: b` with `else: e` as an `if` under the head `$else`,
whose first block holds the loop alone. Once inference has given a `for` its
iterator, the loop is one that ends by `break` alone:

```
while True:
    if c:
        b
    else:
        e
        break
```

A `break` in `b` thus leaves past `e`, and each side has its own path to what
follows, on which its values die. A `break` or a `continue` in `e` belongs to
the loop around. When nothing in `b` leaves the loop, `e` stands after the
loop instead. Otherwise such a jump leaves this loop first, with a hidden
variable that says where it goes on.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

mutual
/-- Whether the statement `s` holds a jump that `p` accepts and that is one of
the loop around it. -/
def Stmt.ownJump (p : LoopExit → Bool) : Stmt → Bool
  | .loopExit k => p k
  | .ifElse _ a b => blockOwnJump p a || blockOwnJump p b
  | _ => false

/-- Whether the block holds a jump that `p` accepts and that is one of the loop
around it. -/
def blockOwnJump (p : LoopExit → Bool) : List Stmt → Bool
  | [] => false
  | s :: ss => Stmt.ownJump p s || blockOwnJump p ss
end

/-- The number that the hidden variable of an `else` block holds for a jump
of the kind `k`. It is 0 when there is none. -/
def jumpCode (k : LoopExit) : Expr := .int (if k == .breakLoop then 1 else 2)

mutual
/-- The statement of an `else` block, with each jump that belongs to the loop
around recorded in the variable `j`, and a `break` in its place. The failure of
a case (#1810) stays in its `match`. -/
def Stmt.recordJumps (j : Name) : Stmt → List Stmt
  | .loopExit .nextCase => [.loopExit .nextCase]
  | .loopExit k => [.assign (.var j) (jumpCode k), .loopExit .breakLoop]
  | .ifElse c a b => [.ifElse c (blockRecordJumps j a) (blockRecordJumps j b)]
  | s => [s]

/-- The statements of an `else` block with their jumps recorded
(`Stmt.recordJumps`). -/
def blockRecordJumps (j : Name) : List Stmt → List Stmt
  | [] => []
  | s :: ss => Stmt.recordJumps j s ++ blockRecordJumps j ss
end

/-- The head of a loop with an `else` block once inference has rewritten it,
when the condition of the loop is a `case` (#1810). It is `$else` for any other
loop. -/
def caseElse : Expr := .call "$elsecase" []

/-- What a loop runs before each test of its condition, the condition, and
its body. A condition that needs statements of its own stands in the body, as
an `if` that leaves the loop. So does a condition that is a `case`, which
`byCase` says: the last statement of the body leaves the loop when the pattern
does not match (#1810), and one that always matches never does. -/
def loopParts (byCase : Bool) (c : Expr) (body : List Stmt) : List Stmt × Expr × List Stmt :=
  if byCase then
    match body.getLast? with
    | some (.ifElse test rest [.loopExit .breakLoop]) => (body.dropLast, test, rest)
    | _ => ([], c, body)
  else
  let exits : Stmt → Bool
    | .ifElse _ [] [.loopExit .breakLoop] => true
    | _ => false
  let hidden := match body.head? with
    | some (.decl x _ _) => x.startsWith condMark
    | _ => false
  let (first, rest) := body.span (!exits ·)
  let hidden := hidden || first.any fun
    | .refDecl x _ | .decl x _ _ => x.startsWith placeName
    | _ => false
  match c, hidden, rest with
  | .bool true, true, .ifElse test _ _ :: rest => (first, test, rest)
  | _, _, _ => ([], c, body)

/-- What starts the name of the variable that holds the iterator of a loop over a
struct of the program. No program can write it. -/
def iteratorName : Name := "$iterator"

/-- Whether `e` asks the iterator of a loop (`iteratorName`) for an element, or for
a pointer to one. -/
def asksIterator : Expr → Bool
  | .method (.var it) _ _ => it.startsWith iteratorName
  | .method (.deref _ e) "$pointer" [] => asksIterator e
  | _ => false

/-- What a round of a loop over an iterator of the program runs first, up to where
it asks for an element, that, and the rest of the round, when `body` is the body of
one that ends where the iterator has nothing left. What comes first finds the place
that the loop assigns to. -/
def asksFirst? : List Stmt → Option (List Stmt × List Stmt × List Stmt)
  | .ifElse (.call "$try" []) [.assign h e] [.loopExit .breakLoop] :: rest =>
    if asksIterator e then some ([], [.assign h e], rest) else none
  | s@(.decl ..) :: ss | s@(.refDecl ..) :: ss =>
    (asksFirst? ss).map fun (first, ask, rest) => (s :: first, ask, rest)
  | _ => none

/-- Whether nothing runs after the statement `s` in its block. -/
def leaves : Stmt → Bool
  | .ret _ | .loopExit _ | .expr (.call "$raise" _) => true
  | _ => false

/-- The statements `ss` with a name of its own for each variable that they
declare, but for those of the blocks in them: one with the number `n`. -/
def ownNames (n : Nat) (ss : List Stmt) : List Stmt :=
  let own := ss.filterMap fun
    | .decl x _ _ | .refDecl x _ => some (x, x ++ "$else" ++ toString n)
    | _ => none
  (Stmt.blockUnshadow [own] 0 shadowName ss).1

/-- The statements `setup`, then the loop on `c` with the body `body`, and its
`else` block `e`. The variables of `setup` and those that the condition needs
get names of their own with the number `n`: those of `e` have the same ones
otherwise. Whether the condition is a `case` is `byCase` (`loopParts`). -/
def joinElse (byCase : Bool) (n : Nat) (setup : List Stmt) (c : Expr) (body e : List Stmt) : List Stmt :=
  let whole := ownNames n (setup ++ [.whileLoop c body])
  let (setup, c, body) := match whole.getLast? with
    | some (.whileLoop c body) => (whole.dropLast, c, body)
    | _ => (setup, c, body)
  let (first, test, rest) := loopParts byCase c body
  let head := ownNames n (first ++ [.ifElse test rest []])
  let (first, test, rest) := match head.getLast? with
    | some (.ifElse test rest _) => (head.dropLast, test, rest)
    | _ => (first, test, rest)
  let asked : Option (List Stmt × List Stmt × List Stmt) := do
    let (first, ask, rest) ← asksFirst? body
    let parts := ownNames n (first ++ [.ifElse (.bool true) ask rest])
    let some (.ifElse _ ask rest) := parts.getLast? | none
    return (parts.dropLast, ask, rest)
  let rest := (asked.map (·.2.2)).getD rest
  let jumps := blockOwnJump (· != .nextCase) e
  if jumps && !blockOwnJump (· == .breakLoop) rest then setup ++ [.whileLoop c body, .ifElse (.bool true) e []] else
  let j := "$jump" ++ toString n
  let e' := if jumps then blockRecordJumps j e else e
  let e' := if e'.getLast?.any leaves then e' else e' ++ [.loopExit .breakLoop]
  let loop : Stmt := .whileLoop (.bool true) (match asked with
    | some (first, ask, rest) => first ++ .ifElse (.call "$try" []) ask e' :: rest
    | none => first ++ [.ifElse test rest e'])
  if !jumps then setup ++ [loop] else
  let went (k : LoopExit) : Expr := .binary .eq (.place (.var j)) (jumpCode k)
  .decl j .int (some (.int 0)) :: setup ++
    [loop, .ifElse (went .breakLoop) [.loopExit .breakLoop] [],
     .ifElse (went .continueLoop) [.loopExit .continueLoop] []]

mutual
/-- The statement with each loop that has an `else` block as `joinElse` gives
it. The state counts them. -/
def Stmt.joinElses : Stmt → StateM Nat (List Stmt)
  | .ifElse c a b => do
    let a ← blockJoinElses a
    let b ← blockJoinElses b
    let byCase := c == caseElse
    match a.getLast? with
    | some (.whileLoop w body) =>
      if !byCase && c != .call "$else" [] then return [.ifElse c a b]
      let n ← get
      set (n + 1)
      pure (joinElse byCase n a.dropLast w body b)
    | _ => pure [.ifElse c a b]
  | .whileLoop c body => do pure [.whileLoop c (← blockJoinElses body)]
  | s => pure [s]

/-- The statements of a block, each as `Stmt.joinElses` gives it. -/
def blockJoinElses : List Stmt → StateM Nat (List Stmt)
  | [] => pure []
  | s :: ss => do pure ((← Stmt.joinElses s) ++ (← blockJoinElses ss))
end

/-- The program with the `else` block of each loop where the loop ends. -/
def joinLoopElses (prog : Program) : Program :=
  let block (b : List Stmt) : List Stmt := ((blockJoinElses b).run 0).1
  let fn (fd : FunDecl) : FunDecl := { fd with body := block fd.body }
  { prog with
    funs := prog.funs.map fn
    structs := prog.structs.map fun sd => { sd with
      init := sd.init.map fn, replacedInits := sd.replacedInits.map fn
      methods := sd.methods.map fn, deinit := sd.deinit.map block } }

end MojoGrimoire.Parse
