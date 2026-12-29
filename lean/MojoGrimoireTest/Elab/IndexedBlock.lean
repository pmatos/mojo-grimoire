import MojoGrimoire.Elab.Elaborate

/-!
The live and owned work of the body traversal. Include constructing the
indexes, all their probes, changes and reads, and the ordered lists made
at control edges. Scope and type lookup, the summary trees and the work
inside ordinary operations are separate from this count. Compare against
a lower bound on the former work, just the unavoidable ownership scans.
-/

namespace MojoGrimoireTest.Elab.IndexedBlock

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Elab

private def x : Place := .var "x"
private def y : Place := .var "y"
private def a : Place := .field x "a"
private def z : Place := .index x (.int 0)
private def t : Place := .transferred x

private def slots := slotsOf [] [] []
private def prog : Program := { structs := [], funs := [] }
private def ctx : Ctx := { prog, sl := slots, env := [], params := [], owned := [a, x, y, x, z, t] }

private def agree (c : Ctx) (b : List Stmt) (after : List Place) : Bool :=
  let ts := treeBlock c.prog c.sl c.env b
  let ws := (LaterWrites.block c.sl (Counted.contains c.mustWrite) b).trees
  (BlockPlan.run c b ts ws after).value == passBlock c b ts ws after

-- Neither a mark for a different place at the same path nor a kill
-- below a use can suppress the use or a second copy in its group.
private def live := (LiveLayers.start [x, t, y, x, z, y]).value
private def first := (live.step [x, x] [x, t]).value
private def second := (first.step [z, t, z] [x]).value

#guard first.read.value == [x, x, y, z, y]
#guard second.read.value == [z, t, z, y, y]
#guard !(LiveLayers.member second.marks x).value && (LiveLayers.member second.marks t).value
#guard (BlockPlan.release (OwnedIndex.build ctx.owned).value [[y]] [x, y, a, x] (· == x)).value ==
  [.dropIfPresent x, .dropIfPresent x, .drop y]
#guard (BlockPlan.withParts (OwnedIndex.build [a, y, a]).value [x, x]).value == [x, a, a, x, a, a]
#guard (BlockPlan.orphans [a, y, a] [y, y]).value == [a, a]

private def read (p : Place) : Stmt := .print [.place p]
private def put (p : Place) : Stmt := .assign p (.binary .add (.place p) (.int 1))
private def test : Expr := .binary .gt (.place y) (.int 0)
private def repeatBody : List Stmt :=
  [.ifElse test [.decl "x" .int (some (.int 1)), read x]
    [.decl "y" .int none, .decl "x" .int (some (.int 2)), read y],
   .decl "x" .int (some (.int 3)), put x]

#guard (BlockPlan.locals repeatBody).value == [x, y]
#guard (BlockPlan.repeated (declaredNamesBlock [] repeatBody)).value.2 == ["x", "x"]
#guard agree {ctx with again := ["x"], env := [("y", .int)]} repeatBody [x, x, y]
#guard agree ctx [.refDecl "r" (.place x), put (.var "r"), read y] [t, z, t]
#guard agree ctx [.print [test], read y, .print [test]] [x, x, y]
#guard agree {ctx with sl.aliases := [("r", [x, y, x])]} [put (.var "r"), read a] []
#guard agree ctx [.whileLoop test [.ifElse test [put x] [read a], .loopExit .breakLoop]] [y, y]
#guard agree {ctx with sl.parts := [a, a]} [put a, .assign x (.place y), read x] [y]
#guard agree ctx [.decl "x" .int (some (.call "f" [.place y])), .discard (.transfer x),
  .assign z (.place y), .ret none] [y, x]

#guard agree ctx [.decl "u" .int (some (.call "f" [.place x, .transfer y, .place a, .place x]))] [x, x]
#guard agree ctx [.ifElse (.call "$finally" []) [put x] [read a]] [t, z]
#guard agree ctx [.decl "u" .int (some (.binary .and (.bool false) (.place a))),
  .print [.transfer x, .place a]] [x, x]

-- An assigned field beside a sibling of the same root. Their
-- occurrences belong to each enclosing slot, even a repeated one.
private def fields : Slots := { slots with parts := [a, .field x "b", a, .field y "c"] }
#guard (BlockPlan.order fields [x, x] []).value ==
  ([.field y "c", x, a, .field x "b", a, x, a, .field x "b", a],
   [.field y "c", x, a, .field x "b", a, x, a, .field x "b", a], [])

private def bindings (n : Nat) : List Stmt :=
  let indices := List.range n
  indices.map (fun k => .decl s!"v{k}" .int (some (.int k))) ++
    indices.map (fun k => .refDecl s!"r{k}" (.place (.var s!"v{k}"))) ++
    indices.map (fun k => put (.var s!"r{k}")) ++
    indices.map (fun k => read (.var s!"v{k}"))

private def wide (n : Nat) : List Stmt :=
  let indices := List.range n
  indices.map (fun k => .decl s!"v{k}" (.struct "C") (some (.call "C" [.int k]))) ++
    indices.map (fun k => read (.var s!"v{k}"))

private def loops : Nat → List Stmt
  | 0 => [read y]
  | k + 1 =>
    let name := s!"v{k}"
    [.decl name (.struct "C") (some (.call "C" [])),
      .whileLoop test (loops k ++ [.assign (.var name) (.call "C" []), read y])]

-- The small instances actually destroy the fresh value at each
-- assignment and each referenced variable at its final print.
#guard (BlockPlan.body prog slots [("y", .int)] [] (bindings 1) []).value ==
  bindings 1 ++ [.drop (.var "v0")]
#guard (BlockPlan.body prog slots [("y", .int)] [] (loops 1) []).value ==
  [.decl "v0" (.struct "C") (some (.call "C" [])), .drop (.var "v0"),
   .whileLoop test [read y, .assign (.var "v0") (.call "C" []), .drop (.var "v0"), read y]]

/-- The two ownership selections for a single last use with no held
result. These are the outer filter of `dropsAfter` and the final
`drops` of `dropGroups`. Count no other groups or work. -/
private def scan (owned wanted : List Place) : Counted (List Place) :=
  Counted.filter (Counted.contains wanted) owned

private theorem scan_eq (owned wanted : List Place) :
    (scan owned wanted).value = owned.filter wanted.contains := by
  simp only [scan, Counted.filter_value, Counted.contains_value]

/-- Each sequence of reads ends each local at its print. Each loop
ends its fresh value at the assignment. Count only those singleton
releases, one per local, in the body's actual destruction order.
There are no parts to prune or references returned at these points. -/
private def old (b : List Stmt) : Nat :=
  let owned := (BlockPlan.locals b).value.reverse
  owned.foldl (fun w p =>
    let chosen := scan owned [p]
    let out := scan owned (outerOnly chosen.value)
    w + chosen.work + out.work) 0

private def measure (b : List Stmt) : IO (Nat × Nat) := do
  let r := BlockPlan.body prog slots [("y", .int)] [] b []
  if r.value.isEmpty then throw (IO.userError "empty body")
  return (old b, r.work)

private def scaling (name : String) (body : Nat → List Stmt) (n : Nat) : IO Unit := do
  let (scan, small) ← measure (body n)
  let (double, large) ← measure (body (2 * n))
  IO.println s!"{name}: scans {scan} → {double}, indexed {small} → {large}"
  unless scan * 3 ≤ double && small > 0 && large < small * 3 && large < double do
    throw (IO.userError s!"{name}: scans {scan} → {double}, indexed {small} → {large}")

/-- The call needs the ordered continuation at every print. Even with
no live slots, retaining every layer would make these reads quadratic. -/
private def printWork (n : Nat) : IO Nat := do
  let rd : FunDecl := ⟨"rd", [⟨.read, "x", .int⟩], .int, [.ret (some (.place x))], none, false⟩
  let b := List.replicate n (Stmt.print [.call "rd" [.int 1]])
  let r := BlockPlan.body {prog with funs := [rd]} slots [] [] b []
  unless r.value == b do throw (IO.userError "unexpected change to printed calls")
  return r.work

#eval do
  let small ← printWork 128
  let large ← printWork 256
  IO.println s!"repeated printed calls: indexed {small} → {large}"
  unless small > 0 && large > small && large < 3 * small do
    throw (IO.userError s!"repeated printed calls: indexed {small} → {large}")

#eval do
  scaling "constructor calls then reads" wide 128
  scaling "nested loop stores" loops 128
  scaling "delayed reference stores" bindings 128
  scaling "delayed stores in a branch" (fun n => [.ifElse test (bindings n) []]) 128

end MojoGrimoireTest.Elab.IndexedBlock
