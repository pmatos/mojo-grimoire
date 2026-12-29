import MojoGrimoire.Elab.ElaborateTree
import MojoGrimoireTest.Elab.MustMembers

/-!
What the rest of each block assigns, found in one pass over a body (#1004,
#971). The comparison counts the previous walks of a suffix after a
reference binding, including the alias and membership searches inside each
join, and those of the blocks inside a branch or a loop. This is a partial
cost comparison. It charges no work for a compound statement's own summary
and counts even the first statement eagerly. The new pass
(`LaterWrites.block`, which elaboration runs) charges the construction of
each demanded summary and all its reads by the statements. Neither count includes
scope construction, liveness or the other work of producing the statements.
-/

namespace MojoGrimoireTest.Elab.FlatBlocks

open MojoGrimoire.Core MojoGrimoire.Elab MojoGrimoire.Check
open MojoGrimoireTest.Elab.MustMembers

/-- Count writes at one statement. The scaling cases are straight-line
blocks, so there is no conditional intersection here. -/
private def oldOwn (sl : Slots) : Stmt → Counted (List Place)
  | .assign p _ =>
    let bound := Counted.bound sl.aliases (splitPlace p).1
    if bound.value then ⟨[], bound.work⟩ else
      let writes := OpenMust.assignment sl p
      ⟨writes.value, bound.work + writes.work⟩
  | s => ⟨mustWriteJoin sl s, 0⟩

private theorem oldOwn_eq (sl : Slots) (s : Stmt) :
    (oldOwn sl s).value = mustWriteJoin sl s := by
  cases s with
  | assign p e =>
    cases h : (sl.aliases.lookup (splitPlace p).1).isSome <;>
      cases hs : (OpenMust.slot sl p).value <;>
        simp [oldOwn, Counted.bound_value, mustWriteJoin, OpenMust.slot_value, OpenMust.assignment,
          Counted.filter_value, Slots.defines, h, hs]
  | _ => rfl

private def join (sl : Slots) (s : Stmt) (tail : List Place) : Counted (List Place) :=
  let own := oldOwn sl s
  let joined := scannedJoin own.value tail
  ⟨joined.value, own.work + joined.work⟩

private theorem join_eq (sl : Slots) (s : Stmt) (tail : List Place) :
    (join sl s tail).value = unionInto (mustWriteJoin sl s) tail := by
  simp only [join, scannedJoin_eq, oldOwn_eq]

/-- Count the walk in the scope before a reference was bound. -/
private def walk (sl : Slots) (after : List Place) : List Stmt → Counted (List Place)
  | [] => ⟨after, 0⟩
  | .ret _ :: _ => ⟨[], 1⟩
  | s :: rest =>
    let tail := walk sl after rest
    let here := join sl s tail.value
    ⟨here.value, 1 + tail.work + here.work⟩

private theorem walk_eq (sl : Slots) (after : List Place) (b : List Stmt) :
    (walk sl after b).value = mustWriteBlockJoin sl b after := by
  induction b with
  | nil => rfl
  | cons s rest ih => cases s <;> simp only [walk, mustWriteBlockJoin, join_eq, ih]

private def step (sl : Slots) (s : Stmt) (rest : List Stmt) (must after : List Place) :
    Counted (List Place) :=
  let binding (x : Name) : Counted (List Place) :=
    let bound := Counted.bound sl.aliases x
    if bound.value then ⟨must, bound.work⟩ else
      let found := Counted.any (fun t => ⟨assignsTo x t, 0⟩) rest
      let scan := if found.value then walk sl after rest else ⟨must, 0⟩
      ⟨scan.value, bound.work + found.work + scan.work⟩
  match s with
  | .ret _ => ⟨[], 0⟩
  | .refDecl x _ => binding x
  | .decl x t _ => if iteratorArray t || holdsPointer t then binding (aliasName x t) else ⟨must, 0⟩
  | s => join sl s must

private theorem step_eq (sl : Slots) (s : Stmt) (rest : List Stmt) (must after : List Place) :
    (step sl s rest must after).value = mustStep sl s rest must after := by
  have h (x : Name) : rest.any (assignsTo x) = assignsToBlock x rest := by
    induction rest <;> simp_all only [List.any_cons, assignsToBlock, List.any_nil]
  cases s with
  | refDecl x _ =>
    cases hb : (sl.aliases.lookup x).isSome <;> cases hf : assignsToBlock x rest <;>
      simp [step, Counted.bound_value, Counted.any_value, h, hb, hf, walk_eq, mustStep]
  | decl x t _ =>
    cases hb : (sl.aliases.lookup (aliasName x t)).isSome <;>
      cases hf : assignsToBlock (aliasName x t) rest <;>
        simp [step, Counted.bound_value, Counted.any_value, h, hb, hf, walk_eq, mustStep] <;> split <;> rfl
  | _ => simp only [step, mustStep, join_eq]

mutual
/-- The blocks inside a statement, each made explicit with the writes after it. -/
private def oldInside (ctx : Ctx) : Stmt → Nat
  | .ifElse _ a b => (old ctx a).work + (old ctx b).work
  | .whileLoop _ a => (old ctx a).work
  | _ => 0

private def old (ctx : Ctx) : List Stmt → Counted (List Place)
  | [] => ⟨ctx.mustWrite, 0⟩
  | s :: rest =>
    let (sl, env) := scopeAfter ctx.prog ctx.sl ctx.env s
    let tail := old { ctx with sl, env } rest
    let here := step ctx.sl s rest tail.value ctx.mustWrite
    ⟨here.value, 1 + here.work + tail.work + oldInside { ctx with mustWrite := tail.value } s⟩
end

private theorem old_eq (ctx : Ctx) (b : List Stmt) :
    (old ctx b).value = mustWriteBlock ctx.sl b ctx.mustWrite := by
  induction b generalizing ctx with
  | nil => simp only [old, mustWriteBlock]
  | cons s rest ih =>
    simp only [old, step_eq, ih]
    exact mustStep_eq ctx.prog ctx.sl ctx.env s rest ctx.mustWrite

private def ctx : Ctx :=
  { prog := { structs := [], funs := [] }, sl := slotsOf [] [] [], owned := [], env := [], params := [] }

private def x : Place := .var "x"
private def a : Place := .field x "a"
private def b : Place := .field x "b"
private def write (p : Place) : Stmt := .assign p (.call "C" [])
private def fieldCtx : Ctx :=
  { ctx with owned := [x, a, b], sl := slotsOf [] [a, b] [], mustWrite := [b] }

/-- Run the real statement callback and force even the usually unused
ordered list of writes. -/
private def full (c : Ctx) (body : List Stmt) (ts : List LiveTree := []) :=
  let r := elabBlockPass c body ts [x]
  (r.1, r.2.1, r.2.2.get)

private def fields := [write x, write a, write a]

#guard (full fieldCtx fields).2.2 == [x, a, b]
#guard (full fieldCtx fields [.step .next LiveSum.id]) == full fieldCtx fields
#guard (full fieldCtx [.decl "u" .int none]).2.1 == [.decl "u" .int none]
#guard (full fieldCtx [write a, .ret none, write b]).2.2 == [a]
#guard (full fieldCtx [.refDecl "x" (.place (.var "y")), write a]).2.2 == [a, b]
#guard (full { fieldCtx with sl.aliases := [("x", [a])] } [write x, write a]).2.2 == [b]
#guard (full { fieldCtx with sl := slotsOf [("x", ["a"])] [] [] } [write a]).2.2 == [a, b]

private def read (sl : Slots) (s : Stmt) (rest : List Stmt) :=
  LaterWrites.known (LaterWrites.ask (OpenMust.block sl rest).value sl (Counted.contains [b]))
    (Flat.candidates sl s (OpenMust.stmt sl s).value)

#guard (read fieldCtx.sl (write x) [write a]).value == [a, b]
#guard (read fieldCtx.sl (write x) [write a, .ret none, write b]).value == [a]
#guard (read { fieldCtx.sl with parts := [b, a, a] } (write x) [write a]).value == [b, a, a]
#guard (read { fieldCtx.sl with aliases := [("x", [a])] } (write x) [write a]).value == []
#guard (read { fieldCtx.sl with aliases := [("x", [a])] } (.decl "x" .int (some (.int 0)))
  [write a, write b]).value == [b]

-- Three candidates, two written parts. The queries inspect three
-- entries and forward one question. Selecting the candidates costs three
-- visits. Measuring both lengths and charging all possible lookups adds eleven.
#guard (read fieldCtx.sl (write x) [write a]).work == 18
#guard (read fieldCtx.sl (write x) [write a, .ret none, write b]).work == 12
-- Both queries hit an assignment. Each visits two aliases before
-- forwarding its question to the single inherited slot.
#guard (read { fieldCtx.sl with aliases := [("z", []), ("x", [a])] }
  (.decl "x" .int (some (.int 0))) [write a, write b]).work == 20
-- The summaries cost 21, and the questions of the three statements 26.
#guard (LaterWrites.block fieldCtx.sl (Counted.contains [b]) fields).work == 47

-- Two misses, each followed by one step outwards, then a hit. Even a
-- redundant call through an empty suffix costs one forwarding step.
private def inherited := LaterWrites.ask ⟨[a], true⟩ ctx.sl (Counted.contains [b])
#guard (LaterWrites.ask ⟨[x], true⟩ ctx.sl inherited b).work == 5
#guard (LaterWrites.ask ⟨[x], true⟩ ctx.sl
  (LaterWrites.ask ⟨[], true⟩ ctx.sl inherited) b).work == 6
#guard ((LaterWrites.query ⟨[], true⟩ ctx.sl inherited).run b).work == 3
#guard !((LaterWrites.query ⟨[], false⟩ ctx.sl inherited).run b).value

-- Even with assigned parts elsewhere, neither an empty summary nor a
-- lone whole variable needs an alias lookup. A lone field may still die
-- on its own when a parameter dies field by field.
private def withAlias := { fieldCtx.sl with aliases := [("z", [])] }
#guard (Flat.candidates withAlias (write x) []).work == 0
#guard (Flat.candidates withAlias (write x) [x]).work == 0
#guard (Flat.candidates withAlias (write a) [a]).value == [a]

-- A child can observe inherited writes even though the parent statement
-- itself defines no slots.
#guard !Flat.simple (.ifElse (.bool true) [write a] [write b])
#guard !Flat.simple (.whileLoop (.bool true) [.loopExit .breakLoop])
private def inside (body : List Stmt) : List (List Place) × List (List Place) × List (List Place) :=
  let ws := (LaterWrites.block fieldCtx.sl (Counted.contains [b]) body).trees
  (ws.map (·.known), ws.flatMap (·.yes.map (·.known)), ws.flatMap (·.no.map (·.known)))
private def test : Expr := .place (.var "t")
#guard inside [.ifElse test [write x] [write a], write a] == ([[], []], [[a, b]], [[a]])
#guard inside [.ifElse test [write x, .ret none] [write x], .ret none] == ([[], []], [[], []], [[]])
#guard inside [write x, .ifElse test [write a] [write a, write b]] == ([[a, b], []], [[]], [[], [b]])
#guard inside [write x, .ifElse test [write a] []] == ([[b], []], [[]], [])
#guard inside [.whileLoop test [write x, .refDecl "x" (.place (.var "y"))], write a] ==
  ([[], []], [[a, b], []], [])

private def twice (n : Nat) : List Stmt :=
  let xs := List.range n
  let stores := xs.map fun i => Stmt.assign (.var s!"y{i}") (.call "C" [])
  xs.map (fun i => Stmt.decl s!"y{i}" (.struct "C") (some (.call "C" []))) ++ stores ++ stores

private def refs (n : Nat) : List Stmt :=
  let xs := List.range n
  xs.map (fun i => Stmt.decl s!"y{i}" (.struct "C") (some (.call "C" []))) ++
    xs.flatMap (fun i => [Stmt.refDecl s!"r{i}" (.place (.var s!"y{i}")),
      .assign (.var s!"r{i}") (.call "C" [])]) ++
    xs.map (fun i => Stmt.print [.place (.field (.var s!"y{i}") "id")])

private def branch (b : List Stmt) : Stmt := .ifElse test b []

/-- Bind all references before the first store, starting with the oldest
binding. Searching the aliases at each store would take n(n+1)/2 visits. -/
private def separated (n : Nat) : List Stmt :=
  let xs := List.range n
  xs.map (fun i => Stmt.decl s!"y{i}" (.struct "C") (some (.call "C" []))) ++
    xs.map (fun i => Stmt.refDecl s!"r{i}" (.place (.var s!"y{i}"))) ++
    xs.map (fun i => write (.var s!"r{i}"))

/-- As `refs`, but each store lies in a branch of its own after its binding. -/
private def branching (n : Nat) : List Stmt :=
  let xs := List.range n
  xs.map (fun i => Stmt.decl s!"y{i}" (.struct "C") (some (.call "C" []))) ++
    xs.flatMap (fun i => [Stmt.refDecl s!"r{i}" (.place (.var s!"y{i}")),
      branch [.assign (.var s!"r{i}") (.call "C" [])], .assign (.var s!"r{i}") (.call "C" [])])

private def cost (b : List Stmt) : Nat := (LaterWrites.block ctx.sl (Counted.contains []) b).work

private def scaling (name : String) (body : Nat → List Stmt) (n : Nat) : IO Unit := do
  let small := body n
  let large := body (2 * n)
  let a := (old ctx small).work
  let b := (old ctx large).work
  let c := cost small
  let d := cost large
  unless a * 3 ≤ b && c > 0 && d < c * 3 && d < b do
    throw (IO.userError s!"{name}: old {a} → {b}, new {c} → {d}")

#eval do
  scaling "repeated assignment" twice 400
  scaling "stores through references" refs 200
  scaling "repeated assignment in a branch" (fun n => [branch (twice n)]) 400
  scaling "stores through references in a branch" (fun n => [branch (refs n)]) 200
  scaling "stores through references in a loop" (fun n => [.whileLoop test (refs n)]) 200
  scaling "a branch after each binding" branching 100
  scaling "separated bindings and stores" separated 64
  scaling "separated bindings and stores in a branch" (fun n => [branch (separated n)]) 64

/-- Every level asks about the same proper part. No level guarantees a
later write, so wrapping the inherited query at each level would pass
each question through every enclosing block. -/
private def nestedCost (wrap : List Stmt → Stmt) (n : Nat) : Nat :=
  let body := (List.range n).foldl (fun rest _ => [write a, wrap rest]) []
  (LaterWrites.block (slotsOf [] [a] []) (Counted.contains []) body).work

#eval do
  let check (name : String) (wrap : List Stmt → Stmt) : IO Unit := do
    let small := nestedCost wrap 100
    let large := nestedCost wrap 200
    unless small > 0 && large ≤ 2 * small + 1 do
      throw (IO.userError s!"nested writes to one part in {name}: {small} → {large}")
  check "branches" branch
  check "loops" (.whileLoop test)

/-- Compare the complete result with the ordinary rules, including the
ordered writes, which are normally left suspended. -/
private def agrees (c : Ctx) (body : List Stmt) : Bool :=
  let ordinary := elabBlockLive c body [x]
  let out := full c body (treeBlock c.prog c.sl c.env body)
  out == (ordinary.1, ordinary.2, mustWriteBlock c.sl body c.mustWrite)

private def disjoint (n : Nat) : Stmt :=
  .ifElse test (List.replicate n (write (.var "y"))) (List.replicate n (write (.var "z")))

private def breaking : Nat → List Stmt → List Stmt
  | 0, inner => inner
  | n + 1, inner => [.whileLoop (.bool true) (breaking n inner ++ [.loopExit .breakLoop])]

private def onePart := slotsOf [] [a] []
private def search (body : List Stmt) := LaterWrites.block onePart (Counted.contains []) body

-- An earlier assignment demands the intersection even when it is empty.
-- Overlapping arms preserve the order and repetitions of the open summary.
#guard agrees fieldCtx [write x, disjoint 8]
#guard agrees fieldCtx (write x :: breaking 4 [write a])
#guard (PathWork.common [b, a, x, a] [a, b, b]).value == [b, a, a]
#guard ((search [write a, disjoint 8]).trees.map (·.known)) == [[], []]
#guard ((search (write a :: breaking 4 [write a])).trees.map (·.known)) == [[a], []]
#guard ((search (write a :: breaking 4 [.loopExit .continueLoop, write a])).trees.map (·.known)) ==
  [[], []]

-- A failed case runs the next arm. A path that falls through after a
-- store also keeps the later writes, in order, without the repeated a.
private def cases := Stmt.ifElse casesHead [.loopExit .nextCase] [write a]
#guard ((search [write a, cases]).trees.map (·.known)) == [[a], []]
#guard (search [cases]).summary.get.work == 5
#guard (PathWork.block fieldCtx.sl [write a, write b, write a] none none (some [])).value == some [a, b]
#guard (PathWork.block onePart [.ifElse test [write a] [write a]] none none (some [])).value == some [a]

-- With no prior statement, the trees cost one visit per statement
-- and one copy per whole write. Force the summary separately to count
-- five operations per pair of stores at the intersection. Then exercise
-- the same paths through a preceding field assignment, with a real hit
-- inside the innermost loop and a miss at the branch. The hit also
-- checks the part once when extending the summary of the outer block.
#eval do
  for n in [100, 200] do
    let arms := LaterWrites.block ctx.sl (Counted.contains []) [disjoint n]
    let loops := LaterWrites.block ctx.sl (Counted.contains []) (breaking n [])
    let miss := search [write a, disjoint n]
    let hit := search (write a :: breaking n [write a])
    unless arms.work == 4 * n + 1 && arms.summary.get.work == 5 * n &&
        loops.work == 2 * n && loops.summary.get.work == 2 * n - 1 &&
        miss.work == 11 * n + 7 && hit.work == 4 * n + 19 do
      throw (IO.userError s!"at {n}: arms {arms.work} + {arms.summary.get.work}, loops {loops.work} + {loops.summary.get.work}, miss {miss.work}, hit {hit.work}")

-- An inherited part can be shared across a binding. A return cuts
-- it off, but a write before the return still counts.
#guard inside [.whileLoop test [write x, write b, .ret none], write b] ==
  ([[], [b]], [[b], [], []], [])
#guard inside [.whileLoop test [.refDecl "x" (.place (.var "y")),
  .decl "x" .int (some (.int 0)), write a], write b] == ([[], [b]], [[], [b], []], [])

/-- The first arm hits the head of a long shared continuation. -/
private def shared : Nat → List Stmt
  | 0 => [.ifElse test [write x, .loopExit .breakLoop] []]
  | k + 1 => let t := shared k; [.ifElse test t t]

#eval do
  for n in [100, 200] do
    let y := write (.var "y")
    let nest (endStmt : Stmt) := (List.range n).foldl
      (fun inner _ => [write a, .whileLoop test inner, endStmt]) []
    let overlap := (List.range n).foldl
      (fun inner _ => [Stmt.ifElse test inner [y]]) (List.replicate n y)
    let arms := cost (y :: overlap)
    let suffix := (search (nest y)).work
    let siblings := List.replicate n (Stmt.whileLoop test [write a]) ++ List.replicate n (write b)
    let fieldsCost (body : List Stmt) :=
      (LaterWrites.block fieldCtx.sl (Counted.contains []) body).work
    let repeated := fieldsCost siblings
    let nested := fieldsCost (nest (write b))
    unless arms == 16 * n + 1 && suffix == 10 * n && repeated == 24 * n - 4 && nested ≤ 28 * n do
      throw (IO.userError s!"at {n}: overlap {arms}, suffix {suffix}, siblings {repeated}, nested {nested}")
  for k in [6, 7] do
    let slots := x :: (List.range (2 ^ k)).map (fun i => Place.var s!"y{i}")
    let paths := PathWork.block ctx.sl (shared k) none none (some slots)
    unless paths.value == some [x] && paths.work == 14 * 2 ^ k - 6 do
      throw (IO.userError s!"shared continuation at {k}: {paths.work}")

/-- For repeated whole writes the old join copies the suffix. This
allocation check on the whole function catches a lost compiler
simplification even if the counted pass still works on its own. -/
private def heartbeats (body : List Stmt) : IO Nat := do
  let fd : FunDecl := { name := "main", params := [], result := .noneType, body, origin := none }
  let prog : Program := { structs := [], funs := [fd] }
  let start ← IO.getNumHeartbeats
  let size := (elabFun prog fd).body.length
  if size == 0 then throw (IO.userError "the elaborated body is empty")
  let stop ← IO.getNumHeartbeats
  pure (stop - start)

#eval do
  let _ ← heartbeats (twice 20)
  let check (name : String) (wrap : List Stmt → List Stmt) : IO Unit := do
    let small ← heartbeats (wrap (twice 400))
    let large ← heartbeats (wrap (twice 800))
    unless large < 3 * small do
      throw (IO.userError s!"repeated writes{name} took {small} → {large} heartbeats in elabFun")
  check "" id
  check " in a branch" fun b => [branch b]
  check " in a loop" fun b => [.whileLoop test b]

end MojoGrimoireTest.Elab.FlatBlocks
