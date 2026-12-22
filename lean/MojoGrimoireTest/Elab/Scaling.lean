import MojoGrimoire.Check.Instantiate
import MojoGrimoire.Elab.Elaborate

/-!
Tests of the cost of elaborating deeply nested `if` statements (#304),
also inside a loop, and deeply nested index expressions (#1118): a chain
of subscripts, each the index of the one around it, plain, each copied,
each a sum or each passed to a call, costs about twice as much at twice its
depth, so no level walks the chain below it again. No `if` walks its branches again to find the slots
live before it, so the work grows linearly with the depth: twice the depth
costs about twice the work, not four times. Nested loops are tested at a
large depth too: no loop walks its body again to find the slots live
before it, which it reads from the summaries of the body's liveness
(#811), even where each loop exits with `break` or `continue` (#990),
where a field that each loop's body refills holds a value
until the loop's variable dies, or where each loop has a variable of its
own. A loop around a long body that declares and assigns many variables
costs little more than the body alone, and that body, a long block with no
loop, costs about twice as much at twice its length: no statement walks
the rest of its block again to find what it assigns on every path (#959).
The scan for assigned parts, which scans no loop body twice (#834), is
tested alone. The work is counted in
heartbeats, the allocations that Lean counts, which do not depend on the
load of the machine. The bodies are built as syntax, so the size of their
source, which grows with the square of the depth through its indentation,
plays no part. The blocks of a `try`, of a `finally` and of an `elif` chain
are elaborated once for each copy that the result holds (#1460).
-/

namespace MojoGrimoireTest.Elab.Scaling

open MojoGrimoire.Core MojoGrimoire.Elab

private def a : Expr := .place (.var "a")

/-- `n` nested statements, each made by `wrap` from its inner block, around
`print(a)`. -/
private def nested (wrap : List Stmt → Stmt) : Nat → List Stmt
  | 0 => [.print [a]]
  | n + 1 => [wrap (nested wrap n)]

private def ifs (inner : List Stmt) : Stmt := .ifElse (.binary .gt a (.int 0)) inner []
private def loops (inner : List Stmt) : Stmt := .whileLoop (.binary .lt a (.int 0)) inner

private def ifLoops (inner : List Stmt) : Stmt := ifs [loops inner]

/-- An `if` whose `else` holds `inner`, as an `elif` does. -/
private def elifs (inner : List Stmt) : Stmt := .ifElse (.binary .gt a (.int 0)) [.pass] inner

/-- A `try` with the protected body `body` and the handler `handler`. -/
private def tryAround (body : List Stmt) (handler : List Stmt := [.print [a]]) : Stmt :=
  .ifElse (.call "$try" []) [.ifElse (.call "$success" []) body []] handler

/-- The cleanup `cleanup` of a `finally` around `body`. -/
private def finallyAround (body cleanup : List Stmt) : Stmt :=
  .ifElse (.call "$finally" []) body cleanup

/-- A nest whose loops each have an exit of their own (#990). -/
private def exiting (k : LoopExit) (inner : List Stmt) : Stmt :=
  loops (inner ++ [.loopExit k])

private def w : Place := .var "w"

/-- A loop whose body ends by refilling the field `w.a`. -/
private def refillLoops (inner : List Stmt) : Stmt :=
  .whileLoop (.binary .lt a (.int 0)) (inner ++ [.assign (.field w "a") (.call "C" [])])

/-- Loops nested `n` deep, the one at level `k` after `var xk = C()`, each
loop's body ending by refilling `xk`. -/
private def distinct : Nat → Nat → List Stmt
  | _, 0 => [.print [a]]
  | k, n + 1 =>
    let x := s!"x{k}"
    [.decl x (.struct "C") (some (.call "C" [])),
     .whileLoop (.binary .lt a (.int 0))
       (distinct (k + 1) n ++ [.assign (.var x) (.call "C" []), .print [a]])]

/-- `var yk = C()` for each `k < n`, then `yk = C()` for each. -/
private def flat (n : Nat) : List Stmt :=
  (List.range n).map (fun k => .decl s!"y{k}" (.struct "C") (some (.call "C" []))) ++
  (List.range n).map (fun k => .assign (.var s!"y{k}") (.call "C" []))

/-- Exits in a branch of a loop that also refills a field. -/
private def refillExit (inner : List Stmt) : Stmt :=
  refillLoops (inner ++ [ifs [.loopExit .continueLoop]])

/-- A run of branches before a tail with many slots. Passing that tail
through both branches of every `if` copies it once per `if`. -/
private def beforeTail (n : Nat) : List Stmt :=
  [loops ((List.range n).map (fun _ => ifs [.print [a]]) ++ flat n)]

/-- The structs `C`, with no field, and `W`, with two fields of type `C`. -/
private def structs : List StructDecl :=
  [{ name := "C", fields := [], copying := .none, fieldwiseInit := false, init := none,
     deinit := none, methods := [] },
   { name := "W", fields := [("a", .struct "C"), ("b", .struct "C")], copying := .none,
     fieldwiseInit := true, init := none, deinit := none, methods := [] }]

/-- The function `main` whose body is `var a = 1` followed by `block`. -/
private def mainOf (block : List Stmt) : FunDecl :=
  ⟨"main", [], .noneType, .decl "a" .int (some (.int 1)) :: block, none, false⟩

/-- `xs[xs[…i…]]`, `n` subscripts deep. -/
private def chain : Nat → Expr
  | 0 => .place (.var "i")
  | n + 1 => .place (.index (.var "xs") (chain n))

/-- `xs[xs[…i…].copy()].copy()`, `n` subscripts deep. -/
private def copyChain : Nat → Expr
  | 0 => .place (.var "i")
  | n + 1 => .copy (.index (.var "xs") (copyChain n))

/-- `xs[xs[…i + 0…] + 0]`, `n` subscripts deep. -/
private def sumChain : Nat → Expr
  | 0 => .place (.var "i")
  | n + 1 => .place (.index (.var "xs") (.binary .add (sumChain n) (.int 0)))

/-- `xs[g(xs[g(…i…)])]`, `n` subscripts deep. -/
private def callChain : Nat → Expr
  | 0 => .place (.var "i")
  | n + 1 => .place (.index (.var "xs") (.call "g" [callChain n]))

/-- `print(e)`, after the declarations of `xs` and `i`. -/
private def printIndexed (e : Expr) : List Stmt :=
  [.decl "xs" (.list .int) (some (.list .int [.int 0])),
   .decl "i" .int (some (.int 0)), .print [e]]

/-- The size of the elaborated body of `var a = 1` followed by `block`. -/
private def elaborated (block : List Stmt) : Nat :=
  let fd := mainOf block
  (elabFun { structs := [], funs := [fd] } fd).body.length

/-- The size of the elaborated body of `f(var w: W)` whose body is `var a = 1`
followed by `block`. -/
private def elaboratedFields (block : List Stmt) : Nat :=
  let fd : FunDecl := ⟨"f", [⟨.owned, "w", .struct "W"⟩], .noneType,
    .decl "a" .int (some (.int 1)) :: block, none, false⟩
  (elabFun { structs, funs := [fd] } fd).body.length

/-- The size of the elaborated body of `var a = 1` followed by `block`, in a
program with the structs `C` and `W`. -/
private def elaboratedStructs (block : List Stmt) : Nat :=
  let fd := mainOf block
  (elabFun { structs, funs := [fd] } fd).body.length

/-- The size of the elaborated body of `var a = 1` followed by `block`, in a
program with `def g(x: Int) -> Int`. -/
private def elaboratedCalls (block : List Stmt) : Nat :=
  let g : FunDecl := ⟨"g", [⟨.read, "x", .int⟩], .int, [.ret (some (.place (.var "x")))], none, false⟩
  let fd := mainOf block
  (elabFun { structs := [], funs := [g, fd] } fd).body.length

/-- One more than the number of the assigned parts of that body. -/
private def scanned (block : List Stmt) : Nat :=
  let fd := mainOf block
  (assignedParts { structs := [], funs := [fd] } [] fd.params fd.body).length + 1

/-- The heartbeats that `work` takes on `block`. The result is checked
before the second count, so that the work happens between the two. -/
private def cost (work : List Stmt → Nat) (block : List Stmt) : IO Nat := do
  let start ← IO.getNumHeartbeats
  let size := work block
  if size == 0 then throw (IO.userError "the work gave nothing")
  let stop ← IO.getNumHeartbeats
  pure (stop - start)

/-- Fails unless `work` on `body (2 * n)` costs less than three times what
it costs on `body n`; `work` is elaboration unless given. A first,
discarded count takes the one-time cost of starting the work, which would
otherwise inflate the count at depth `n`. -/
private def linear (name : String) (body : Nat → List Stmt) (n : Nat)
    (work : List Stmt → Nat := elaborated) : IO Unit := do
  let _ ← cost work (body n)
  let small ← cost work (body n)
  let large ← cost work (body (2 * n))
  unless large < 3 * small do
    throw (IO.userError s!"{name}: depth {n} took {small} heartbeats, depth {2 * n} took {large}")

/-- Fails unless the loop `while a < 0` around `body` costs less than three
times what `body` costs alone. -/
private def loopAround (name : String) (body : List Stmt) : IO Unit := do
  let _ ← cost elaboratedStructs body
  let alone ← cost elaboratedStructs body
  let looped ← cost elaboratedStructs [loops body]
  unless looped < 3 * alone do
    throw (IO.userError s!"{name}: the body took {alone} heartbeats, the loop around it {looped}")

/-- A chain of calls returning the same local `a` or its value (#305). -/
private def calls (n : Nat) : Expr :=
  (List.range n).foldl (fun e _ => Expr.call "identity" [e]) a

private def callProgram (byRef : Bool) (block : List Stmt) : Program :=
  let id : FunDecl := ⟨"identity", [⟨if byRef then .ref else .read, "x", .int⟩], .int,
    [.ret (some (.place (.var "x")))], if byRef then some ["x"] else none, false⟩
  { structs := [], funs := [id, mainOf block] }

/-- Measure validation and drop insertion separately so neither can
mask a repeated walk in the other. -/
private def linearCalls (name : String) (byRef : Bool) (body : Expr → List Stmt) : IO Unit := do
  linear s!"checking {name}" (body ∘ calls) 200 fun block =>
    if (MojoGrimoire.Check.checkProgram (callProgram byRef block)).isOk then 1 else 0
  linear s!"elaborating {name}" (body ∘ calls) 200 fun block =>
    (elabFun (callProgram byRef block) (mainOf block)).body.length

#eval do
  linearCalls "reference calls" true fun e => [.print [e]]
  linearCalls "reference calls in a sum" true fun e => [.print [.binary .add e (.int 1)]]
  linearCalls "assignment from reference calls" true fun e =>
    [.decl "b" .int (some (.int 0)), .assign (.var "b") e, .print [.place (.var "b")]]
  linearCalls "value calls" false fun e => [.print [e]]

-- Nested `if` statements, 2,000 and 4,000 deep.
#eval linear "if" (nested ifs) 2000

-- A loop whose body is `if` statements nested 2,000 and 4,000 deep.
#eval linear "if in a loop" (fun n => [loops (nested ifs n)]) 2000

-- Loops nested 8 and 16 deep, directly and each inside an `if`, through
-- the whole elaboration, then 500 and 1,000 deep, and loops that refill
-- the field `w.a` 250 and 500 deep, so that the walks of #811 fail them,
-- and loops each with a variable of its own, 100 and 200 deep, then 400 and
-- 800 deep, which joining what each statement's suffix assigns to what the
-- enclosing levels assign by copying fails (#971), and a loop around a body
-- of 800 statements, which summaries whose work grows with the square of
-- their size fail, and a block of 800 and 1,600 statements with no loop,
-- which walking the rest of the block at each statement fails (#959).
-- Then the scan for assigned parts alone, 2,000 and 4,000 deep, which the
-- first checks guard: a scan that took time exponential in the depth would
-- fail them, not hang here.
#eval do
  linear "loop" (nested loops) 8
  linear "loop in an if" (nested ifLoops) 8
  linear "loop with break" (nested (exiting .breakLoop)) 160
  linear "loop with continue" (nested (exiting .continueLoop)) 160
  linear "continue before refilling a field" (nested refillExit) 40 elaboratedFields
  linear "branches before a long tail" beforeTail 24 elaboratedStructs
  linear "loop, deep" (nested loops) 500
  linear "loop in an if, deep" (nested ifLoops) 500
  linear "loop refilling a field" (nested refillLoops) 250 elaboratedFields
  linear "loops with a variable each" (distinct 0) 100 elaboratedStructs
  linear "loops with a variable each, deep" (distinct 0) 400 elaboratedStructs
  loopAround "a loop around 400 variables" (flat 400)
  linear "a flat block" flat 400 elaboratedStructs
  linear "assigned parts of loops" (nested loops) 2000 scanned
  linear "assigned parts of loops in an if" (nested ifLoops) 2000 scanned

-- Protected bodies, handlers, cleanups and `elif` chains, each nested in the
-- same place of the last. A level whose blocks were elaborated once to find
-- the slots live before them and again for their statements would double the
-- work at each level (#1460).
#eval do
  linear "elif" (nested elifs) 500
  linear "try in a protected body" (nested (tryAround ·)) 40
  linear "try in a handler" (nested (tryAround [.expr (.call "raise" [a])] ·)) 40
  linear "finally in a protected body" (nested (finallyAround · [.print [a]])) 40
  linear "finally in a cleanup" (nested (finallyAround [.print [a]] ·)) 40

-- Index chains 500 and 1,000 subscripts deep.
#eval do
  linear "index chain" (fun n => printIndexed (chain n)) 500
  linear "copied index chain" (fun n => printIndexed (copyChain n)) 500
  linear "summed index chain" (fun n => printIndexed (sumChain n)) 500
  linear "called index chain" (fun n => printIndexed (callChain n)) 500 elaboratedCalls

/-- The declarations and reads of #993. Each read of `v` keeps a
different variable alive, directly or through its own reference. -/
private def wideReads (refs : Bool) (n : Nat) : List Stmt :=
  (List.range n).flatMap fun i =>
    let read (x : Name) := Stmt.print [.place (.field (.var x) "v")]
    if refs then [.refDecl s!"r{i}" (.place (.var s!"y{i}")), read s!"r{i}"]
    else [read s!"y{i}"]

private def wideBlock (refs : Bool) (n : Nat) : List Stmt :=
  (List.range n).map (fun i => .decl s!"y{i}" (.struct "C") (some (.call "C" [.int i]))) ++
    wideReads refs n

/-- Elaboration of the complete block with a printing destructor. -/
private def wideBody (body : List Stmt) : Nat :=
  let c : StructDecl :=
    { name := "C", fields := [("v", .int)], copying := .none, fieldwiseInit := true,
      init := none, deinit := some [.print [.place (.field (.var "self") "v")]], methods := [] }
  let fd := mainOf body
  (elabFun { structs := [c], funs := [fd] } fd).body.length

/-- Liveness of just the reads, with an assigned part in scope.
Reading `w.b` as `w` dies keeps `w.a` live until then. -/
private def wideEntry (body : List Stmt) : List Place :=
  let sl := slotsOf [] [.field w "a"] []
  let prog : Program := { structs, funs := [] }
  liveBlock prog sl [] (.print [.place (.field w "b")] :: body) []

#guard wideEntry (wideReads true 2) == [w, .var "y0", .var "y1", .field w "a"]

-- Guard the liveness walk itself as well as the complete blocks. The
-- latter still copy lists when removing declarations and placing drops,
-- so the bound there is for these sizes, not an asymptotic claim.
#eval do
  linear "live through direct reads" (wideReads false) 100 (fun b => (wideEntry b).length)
  linear "live through references" (wideReads true) 100 (fun b => (wideEntry b).length)
  linear "declarations then reads" (wideBlock false) 64 wideBody
  linear "declarations then references" (wideBlock true) 100 wideBody

end MojoGrimoireTest.Elab.Scaling
