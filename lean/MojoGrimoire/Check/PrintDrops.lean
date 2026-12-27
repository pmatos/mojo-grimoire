import MojoGrimoire.Check.Ownership

/-!
The transfers and drops around a literal argument of `print`, once
the operation's operands are read: the literal is built then, before
`print` writes, and its base places die then. Both the print statement and
`print` used as a value defer them this way.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- Checks the drops that elaboration puts around the literal argument `e`
of `print`, once the operation's operands are read: the literal is built
then, before `print` writes, and its base places die then. -/
def checkPrintLiteralDrops (prog : Program) : Expr → CheckM Unit
  | .withDrops (inner@(.list ..)) pre early post => do
    checkPreCall prog inner pre
    let _ ← endDrops prog (early ++ post) .noneType
  | _ => pure ()

/-- The literals of a `print` argument in the order they are built.
Each group holds the elements to read together and then the places to
move. A literal whose type is still open checks its own first element
as a value, including any transfer (#1158). -/
def printGroups : Expr → List (List Expr × List Place)
  | .list t es =>
    let nested := es.attach.flatMap fun ⟨e, _⟩ => printGroups e
    let ps := if t matches .array .. | .list _ then literalTransfers es else []
    nested ++ [(es, ps)]
  | .withDrops e .. => printGroups e
  | _ => []

/-- A typed literal passed to `print` takes its elements after all
arguments have been evaluated. Each literal reads its places before it
moves its elements. A later literal and the places printed directly
must still be readable after those moves. A computed value has already
been read (#1158). -/
def checkPrintMoves (prog : Program) (args : List Expr) : CheckM Unit := do
  let groups := args.flatMap printGroups
  if groups.all (·.2.isEmpty) then return
  let mut moved := []
  for (es, ps) in groups do
    for e in es do
      for p in ← nestedLocs prog e do
        let origins := resolvePlace (← get).vars p
        if origins.any (fun o => moved.any (overlaps · o)) then discard (readPlace prog p)
    checkExclusive (ps.map fun p => { conv := .mutable, place := p, places := [p] })
    for p in ps do discard (transferPlace prog p)
    moved := ps ++ moved
  for e in args do
    for p in ← lateLocs prog e do
      discard (readPlace prog p)

/-- Checks what `print` does once its arguments `args` are evaluated, given
the changes `ks` recorded when each was: the places among them are read,
its literals are built, the getters it reads late are called, with the
changes they make (`settleSteps`), and what dies there is destroyed. In an explicit
program they move what they take only once all that dies with them is read. -/
def finishPrint (prog : Program) (args : List Expr) (ks : List Nat) : CheckM Unit := do
  recheckPlaces prog args ks
  recheckLiterals prog args ks
  rejectOwed
  settleSteps prog .getters args
  unless gettersHaveCleanup prog args do claimSlots prog
  checkPrintMoves prog args
  let _ ← finishGetterLoads prog args .getters .noneType
  claimSlots prog
  args.forM (checkPrintLiteralDrops prog)

end MojoGrimoire.Check
