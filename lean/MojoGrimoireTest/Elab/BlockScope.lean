import Lean.Compiler.IR.EmitUtil
import MojoGrimoire.Elab.Elaborate
import MojoGrimoire.Check.Abandoned

/-!
First bindings in the block traversal (#971). Measure the same table
updates and probes that supply the scopes of the ordinary rules, apart
from the live and ownership work measured in IndexedBlock. The comparison
charges the old list search just through its first match.
-/

namespace MojoGrimoireTest.Elab.BlockScope

open MojoGrimoire.Core MojoGrimoire.Elab MojoGrimoire.Elab.BlockTable

private def prog : Program := { structs := [], funs := [] }
private def types : TyEnv := [("x", .int), ("x", .bool), ("y", .bool)]
private def sl := (slotsOf [] [] []).indexed types
private def bind (scope : Slots × TyEnv) (r x : Name) :=
  indexedAfter prog scope.1 scope.2 (.refDecl r (.place (.var x)))

private def left := bind (sl, types) "r" "x"
private def right := bind (sl, types) "r" "y"
private def again := bind left "r" "y"
private def chain := bind left "s" "r"

#guard left.1.typeAt left.2 "r" == some .int
#guard right.1.typeAt right.2 "r" == some .bool
#guard again.1.of (.var "r") == [.var "y"]
#guard left.1.of (.var "r") == [.var "x"]
#guard chain.1.of (.field (.var "s") "a") == [.var "x"]
#guard expandPlace prog chain.1 chain.2 (.var "s") == [{place := .var "x", steps := []}]
#guard (bind (sl, types) "u" "absent").1.alias "u" == some [.var "absent"]

-- Changing just the underlying list invalidates even a successful hit.
#guard sl.typeAt [("x", .bool)] "x" == some .bool
#guard ({left.1 with aliases := []} : Slots).of (.var "r") == [.var "r"]
#guard ({left.1 with targets := [("r", .var "y")]} : Slots).of (.var "r") == [.var "y"]
#guard ({left.1 with aliases := [(heldAlias "x", [.var "y"])]} : Slots).of (.var "x") ==
  [.var "x", .var "y"]
#guard (refresh sameTypes (some (fresh types).value) [("z", .int)]).value.entries == [("z", .int)]
#guard ((build [("λ", 1), ("λ", 2), ("λx", 3), ("", 4)]).value.get (key "λ")).value == some 1

-- Each arm starts with the outer types. A local binding can shadow an
-- incoming name without changing the types used at the join.
private def preparation : List Stmt :=
  [.refDecl "r" (.place (.var "x")),
   .ifElse (.place (.var "y")) [.refDecl "r" (.place (.var "y"))]
     [.whileLoop (.bool false) [.refDecl "s" (.place (.var "r"))]],
   .print [.place (.var "r")]]

#guard BlockPreparation.marked prog types preparation == preparation
#guard BlockPreparation.named prog types preparation == preparation
#guard BlockPreparation.numbers prog (BlockPreparation.start types) 7 true preparation ==
  (preparation, 7)

-- A list search gives the same answer. Check the compiled callers as in
-- RefersFrom. The lookup is specialized to each list's equality test.
open Lean IR in
run_meta do
  let env ← getEnv
  for (caller, callee) in [
      (``elabFun, ``indexedSlots), (``elabFun, ``refreshed), (``elabFun, ``callSlots),
      (``callSlots, ``indexedAfter), (``refreshed, ``BlockTable.update),
      (``elabBodyIndexed, ``BlockPlan.body), (``BlockPlan.body, ``Slots.indexed),
      (``BlockPlan.body, ``treeBlock), (``BlockPlan.body, ``BlockPlan.prepared),
      (``BlockPlan.prepared, ``BlockPlan.block), (``BlockPlan.block, ``indexedAfter),
      (``treeBlock, ``indexedAfter), (``indexedAfter, ``refreshed),
      (``scopeAfter, ``boundSlots), (``boundSlots, ``Slots.typeAt),
      (``BlockPlan.store, ``Slots.alias), (``BlockPlan.store, ``Slots.typeAt),
      (``Slots.typeAt, ``BlockTable.lookup), (``Slots.alias, ``BlockTable.lookup),
      (``Slots.target, ``BlockTable.lookup), (``expandPlace, ``BlockTable.lookup)] do
    let some decl := findEnvDecl env caller | throwError "{caller} is not compiled"
    let used := collectUsedDecls env [decl]
    unless used.any (callee.isPrefixOf ·) do
      throwError "expected {caller} to call {callee} for indexed scopes"

private structure Costs where
  old : Nat := 0
  indexed : Nat := 0
  valid : Bool := true

private def add {α : Type} (t : Table α) (x : Name) (costs : Costs) : Costs :=
  let old := Counted.bound t.entries x
  let hit := t.root.get (key x)
  ⟨costs.old + old.work, costs.indexed + hit.work, costs.valid && old.value == hit.value.isSome⟩

-- A loop test uses the same outer variable below each newly introduced
-- local. The lexical parent stays available on returning from the body.
private def nested (n : Nat) : Costs :=
  let base := fresh [("a", Ty.int)]
  let step (acc : Table Ty × Costs) (k : Nat) :=
    let next := refresh sameTypes (some acc.1) ((s!"x{k}", Ty.int) :: acc.1.entries)
    (next.value, add next.value "a" {acc.2 with indexed := acc.2.indexed + next.work})
  ((List.range n).foldl step (base.value, {indexed := base.work})).2

-- Each direct reference looks beneath the previous bindings. Each store
-- needs its own type and alias, and a final read has two absent aliases.
private def delayed (n : Nat) : Costs :=
  let ks := List.range n
  let base := fresh (ks.reverse.map fun k => (s!"v{k}", Ty.int))
  let step (acc : Table Ty × Table (List Place) × Costs) (k : Nat) :=
    let v := s!"v{k}"
    let r := s!"r{k}"
    let t := refresh sameTypes (some acc.1) ((r, Ty.int) :: acc.1.entries)
    let a := refresh sameAliases (some acc.2.1) ((r, [Place.var v]) :: acc.2.1.entries)
    let c := add acc.1 v acc.2.2
    (t.value, a.value, {c with indexed := c.indexed + t.work + a.work})
  let (t, a, cost) := ks.foldl step (base.value, (fresh []).value, {indexed := base.work})
  ks.foldl (fun c k =>
    let v := s!"v{k}"
    let r := s!"r{k}"
    add a (heldAlias v) (add a v (add a r (add t r c)))) cost

private def parameters (n : Nat) : List Param :=
  (List.range n).map fun k => ⟨.read, s!"p{k}", .int⟩

-- Each leading loop advances its continuation but passes its incoming
-- table to the inner loop. Thus every depth pays the very same refresh.
private def leading (n : Nat) : Costs :=
  let types := paramEnv (parameters n)
  let env := types ++ [(resultName, Ty.noneType)]
  let stale := fresh types
  let shared := refresh sameTypes (some stale.value) types
  let full := fresh env
  let rebuild := refresh sameTypes (some stale.value) env
  let reuse := refresh sameTypes (some full.value) env
  ⟨stale.work + n * rebuild.work, stale.work + shared.work + full.work + n * reuse.work,
    rebuild.work == full.work && reuse.work == 1 && reuse.value.entries == env⟩

-- Check the actual body too. Rebuilding the table allocates at every
-- insertion, so the stale tree alone is a negative control for this test.
private def loopCost (n : Nat) : IO (Nat × Nat) := do
  let ps := parameters n
  let scope := indexedSlots [] [] ps
  let env := paramEnv ps ++ [(resultName, Ty.noneType)]
  let b := (List.range n).foldl (fun body _ => [Stmt.whileLoop (.bool false) body]) []
  let fd : FunDecl := { name := "loops", params := ps, result := .noneType, body := b }
  let start ← IO.getNumHeartbeats
  if (treeBlock prog scope env b).isEmpty then throw (IO.userError "missing loop summary")
  let middle ← IO.getNumHeartbeats
  unless elabFun prog fd == fd do
    throw (IO.userError "unexpected destruction in a loop with no owned slots")
  let stop ← IO.getNumHeartbeats
  return (middle - start, stop - middle)

private def scaling (name : String) (run : Nat → Costs) : IO Unit := do
  let s := run 256
  let l := run 512
  IO.println s!"{name}: scopes {s.old} → {l.old}, tables {s.indexed} → {l.indexed}"
  unless s.valid && l.valid && s.old * 3 ≤ l.old && 0 < s.indexed && l.indexed < 3 * s.indexed && l.indexed < l.old do
    throw (IO.userError s!"{name}: scope lookup scaling")

#eval do
  scaling "nested tests" nested
  scaling "delayed bindings, stores and reads" delayed
  scaling "leading loops" leading
  let _ ← loopCost 8
  let (a, c) ← loopCost 64
  let (b, d) ← loopCost 128
  IO.println s!"leading loops: stale tree {a} → {b}, elabFun {c} → {d} heartbeats"
  unless 3 * a ≤ b && 0 < c && d < 3 * c && d < b do
    throw (IO.userError "leading loops must share the full entry scope")

-- The walks for explicit destruction retain only the type environment.
open MojoGrimoire.Check in
#guard
  let prog : Program := { structs := [], funs := [] }
  let env := edgeEnv prog [] (.decl "x" .int (some (.int 1)))
  let bound := edgeEnv prog env (.refDecl "r" (.place (.var "x")))
  bound == [("r", Ty.int), ("x", .int)] && edgeEnv prog bound .pass == bound

end MojoGrimoireTest.Elab.BlockScope
