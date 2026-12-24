import MojoGrimoire.Elab.MustMembers
import MojoGrimoire.Elab.MustWrite

/-!
The cost of summarizing the writes of a suffix (#971, #1004). Each
statement and each inspected list cell counts once. The comparisons
inside membership searches count too, even where nothing is allocated.
The comparison with the old join isolates its scans, using the same open
assignments on both sides. This measures the suffix pass, not a whole
function or the cost of the other analyses.
-/

namespace MojoGrimoireTest.Elab.MustMembers

open MojoGrimoire.Core MojoGrimoire.Elab MojoGrimoire.Check

private def x : Place := .var "x"
private def y : Place := .var "y"
private def a : Place := .field x "a"
private def b : Place := .field x "b"
private def sl : Slots := { slotsOf [] [a, b] [] with aliases := [("y", [x]), ("x", [y])] }
private def unbound : Slots := { sl with aliases := [] }
private def write (p : Place) : Stmt := .assign p (.call "C" [])
private def branches (yes no : List Stmt) (c : Expr := .place (.var "c")) : Stmt := .ifElse c yes no

-- A reference masks a whole write and both parts, preserving an inherited
-- write to one part. The query visits two writes and two bindings,
-- then both inherited slots. A return cuts off the latter search.
private def throughRef := (OpenMust.block sl [write x]).value
#guard !(throughRef.query sl [] x).value && !(throughRef.query sl [] a).value
#guard (throughRef.query sl [b, a] a).value && (throughRef.query sl [b, a] a).work == 6
#guard (throughRef.query unbound [] b).value && (throughRef.query unbound [a] a).work == 2
#guard !(throughRef.query sl [a] b).value
private def cut := (OpenMust.block sl [write x, .ret none, write y]).value
#guard !(cut.query sl [b, a] a).value && (cut.query sl [b, a] a).work == 4
#guard (cut.query unbound [] a).value && !(cut.query unbound [y] y).value

-- Parts and fieldwise names use the same counted scans. A direct field
-- of a fieldwise variable skips the search for that field among parts.
private def fields := { sl with fieldwise := [("y", []), ("x", ["a", "b"])] }
#guard (OpenMust.slot sl b).work == 2 && (OpenMust.slot fields b).work == 2
#guard !(OpenMust.slot fields x).value && (OpenMust.slot fields b).value
#guard (OpenMust.assignment sl b).work == 4 && (OpenMust.assignment sl x).work == 2
#guard (throughRef.retain sl [] [y, x] [a, x]).work == 8

-- Both arms write a, only one writes b. A return in an arm stops the
-- writes in that arm, without cutting off the enclosing suffix.
private def both := branches [write a, write a] [write x]
private def one := branches [.ret none, write a] [write x]
#guard ((OpenMust.block unbound [both]).value.retain unbound [] [x] [b, a, b]).value == [b, b]
#guard ((OpenMust.block unbound [one, write b]).value.retain unbound [] [x] [a, b]).value == [a]
#guard ((OpenMust.block unbound [one]).value.query unbound [a] a).value
#guard !((OpenMust.block unbound [.whileLoop (.bool true) [write a]]).value.query unbound [] a).value

-- The intersection charges a probe in the other arm for each candidate,
-- in addition to visiting that candidate. Five statements, six copies
-- (four in the arms and two at the join), two candidates and three probes.
#guard (OpenMust.block (slotsOf [] [] []) [branches [write x, write y] [write y, write x]]).work == 16

-- An `if` that is always taken writes what its first arm writes.
#guard ((OpenMust.block unbound [branches [write a] [write x] (.bool true)]).value.retain unbound [] [x] [a, b]).value == [b]

/-- Count the scan of the suffix in the old join and the second scan
when an overlap requires filtering, including all membership probes. -/
def scannedJoin (own tail : List Place) : Counted (List Place) :=
  if own.isEmpty then ⟨tail, 0⟩ else
    let overlap := Counted.any (Counted.contains own) tail
    let rest := if overlap.value then Counted.filter (fun q =>
      let hit := Counted.contains own q
      ⟨!hit.value, hit.work⟩) tail else ⟨tail, 0⟩
    let joined := Counted.prepend rest.value own
    ⟨joined.value, overlap.work + rest.work + joined.work⟩

theorem scannedJoin_eq (own tail : List Place) :
    (scannedJoin own tail).value = unionInto own tail := by
  simp only [scannedJoin, unionInto, Counted.any_value, Counted.contains_value, Counted.prepend_value]
  cases own.isEmpty <;> cases tail.any own.contains <;> simp [Counted.filter_value, union]

/-- At each step of the flat tests below, change only how writes join. -/
private def scanned : List Stmt → Counted OpenMust
  | [] => ⟨⟨[], true⟩, 0⟩
  | s :: rest =>
    let tail := scanned rest
    let own := OpenMust.stmt (slotsOf [] [] []) s
    let work := own.work + tail.work + 1
    match s with
    | .ret _ => ⟨⟨[], false⟩, work⟩
    | _ =>
      let joined := scannedJoin own.value tail.value.writes
      ⟨⟨joined.value, tail.value.falls⟩, work + joined.work⟩

private def twice (n : Nat) : List Stmt :=
  let writes := (List.range n).map (fun i => write (.var s!"x{i}"))
  writes ++ writes

private def refs (n : Nat) : List Stmt :=
  (List.range n).flatMap fun i =>
    [.refDecl s!"r{i}" (.place (.var s!"x{i}")), write (.var s!"r{i}")]

/-- Include an unsuccessful query, which inspects every write, and a
successful one with an inherited write. In the reference case this
second query also inspects every binding. -/
private def cost (build : List Stmt → Counted OpenMust) (body : Nat → List Stmt) (n : Nat) : Nat :=
  let aliases := (List.range n).map fun i => (s!"r{i}", [Place.var s!"x{i}"])
  let scope := { slotsOf [] [] [] with aliases }
  let sum := build (body n)
  let q := Place.var s!"r{n - 1}"
  sum.work + (sum.value.query scope [] (.var "missing")).work + (sum.value.query scope [q] q).work

private def scaling (name : String) (body : Nat → List Stmt) (n : Nat) : IO Unit := do
  let old := cost scanned body
  let new := cost (OpenMust.block (slotsOf [] [] [])) body
  let small := new n
  let large := new (2 * n)
  let before := old n
  let doubled := old (2 * n)
  unless before * 3 ≤ doubled && small > 0 && large < small * 3 do
    throw (IO.userError s!"{name}: old {before} → {doubled}, new {small} → {large}")

#eval do
  scaling "repeated writes" twice 400
  scaling "reference bindings" refs 400

end MojoGrimoireTest.Elab.MustMembers
