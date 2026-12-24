import MojoGrimoire.Elab.ElaborateTree
import MojoGrimoireTest.Elab.MustMembers

/-!
Straight-line blocks (#1004). The comparison counts the previous walks
of a suffix after a reference binding, including the alias and membership
searches inside each join. The new pass charges the admission scan,
construction of each summary and all its reads by the actual statements.
Neither count includes scope construction, liveness or the other work of
producing the statements.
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

private def old (ctx : Ctx) : List Stmt → Counted (List Place)
  | [] => ⟨ctx.mustWrite, 0⟩
  | s :: rest =>
    let (sl, env) := scopeAfter ctx.prog ctx.sl ctx.env s
    let tail := old { ctx with sl, env } rest
    let here := step ctx.sl s rest tail.value ctx.mustWrite
    ⟨here.value, 1 + here.work + tail.work⟩

private theorem old_eq (ctx : Ctx) (b : List Stmt) :
    (old ctx b).value = mustWriteBlock ctx.sl b ctx.mustWrite := by
  induction b generalizing ctx with
  | nil => rfl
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
  let r := elabFlat c body ts [x]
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
  Flat.writes sl [b] (OpenMust.block sl rest).value
    (Flat.candidates sl s (OpenMust.stmt sl s).value)

#guard (read fieldCtx.sl (write x) [write a]).value == [a, b]
#guard (read fieldCtx.sl (write x) [write a, .ret none, write b]).value == [a]
#guard (read { fieldCtx.sl with parts := [b, a, a] } (write x) [write a]).value == [b, a, a]
#guard (read { fieldCtx.sl with aliases := [("x", [a])] } (write x) [write a]).value == []
#guard (read { fieldCtx.sl with aliases := [("x", [a])] } (.decl "x" .int (some (.int 0)))
  [write a, write b]).value == [b]

-- Three candidates, two written parts. The queries inspect three
-- entries. Selecting the candidates costs three visits. Measuring both
-- lengths and charging all possible lookups adds eleven.
#guard (read fieldCtx.sl (write x) [write a]).work == 17
#guard (read fieldCtx.sl (write x) [write a, .ret none, write b]).work == 12
-- Both queries hit an assignment. Each visits two aliases before
-- falling back to the single inherited slot.
#guard (read { fieldCtx.sl with aliases := [("z", []), ("x", [a])] }
  (.decl "x" .int (some (.int 0))) [write a, write b]).work == 18
#guard (Flat.run elabStmtTree bareDecl fieldCtx fields [] [x]).reads == 26
#guard (Flat.run elabStmtTree bareDecl fieldCtx fields [] [x]).sum.work == 16

-- A child can observe inherited writes even though the parent statement
-- itself defines no slots. Keep both branching and looping on the tree path.
#guard !Flat.simple (.ifElse (.bool true) [write a] [write b])
#guard !Flat.simple (.whileLoop (.bool true) [.loopExit .breakLoop])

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

private def cost (b : List Stmt) : Nat :=
  let run := Flat.run elabStmtTree bareDecl ctx b [] []
  b.length + run.sum.work + run.reads

private def scaling (name : String) (body : Nat → List Stmt) (n : Nat) : IO Unit := do
  let small := body n
  let large := body (2 * n)
  let a := (old ctx small).work
  let b := (old ctx large).work
  let c := cost small
  let d := cost large
  unless small.all Flat.simple && large.all Flat.simple && a * 3 ≤ b && c > 0 && d < c * 3 && d < b do
    throw (IO.userError s!"{name}: old {a} → {b}, new {c} → {d}")

#eval do
  scaling "repeated assignment" twice 400
  scaling "stores through references" refs 200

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
  let small ← heartbeats (twice 400)
  let large ← heartbeats (twice 800)
  unless large < 3 * small do
    throw (IO.userError s!"repeated writes took {small} → {large} heartbeats in elabFun")

end MojoGrimoireTest.Elab.FlatBlocks
