import MojoGrimoire.Parse.PatternTests
import MojoGrimoire.Parse.Conditionals
import MojoGrimoire.Parse.BindCalls

/-!
The order in which a `match` tests its cases (#1810).

The cases are tried in order, and the tests of a case from left to right.
Neighbouring cases whose next test asks for a case of one part, or whether it
equals a literal, are decided together: what one test says is known for all
of them, so where it holds, those that ask for another case or literal are
passed over, and where it fails, those that ask for the same. The same is
then done with the tests that are left. A case with no test left, or whose
next test looks at another part, ends the group, and what was known is
forgotten after it.

Which case a value has is asked once for a group, and the answer kept in a
hidden variable: the value may die before the choice.

The errors of the tests are found in the same order: those of a group together, then those of
the cases that they lead to. The literals that a text is compared with are no group (#1595).

The result is a tree of `if` statements, which holds the statements of each
case once. Where a case fails, by a test or by its `if` clause, the program
goes on with the cases after its group: they are the second block of an `if`
of `casesHead`, whose first holds the group.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- A case of a `match` while its tests are ordered: its number, the tests
that are left, the statements that it runs once they hold, and whether it can
fail after them, by an `if` clause. -/
structure CaseRow where
  number : Nat
  tests : List PatternTest
  run : LowerM (List Stmt)
  fails : Bool

/-- The jump from a case that fails to the next one. -/
def nextCase : Stmt := .loopExit .nextCase

/-- The block that tries the statements `a`, and where they fail runs `b`. -/
def tried (a b : List Stmt) : Stmt := .ifElse casesHead a b

/-- The statements `ss`, which never run: they are only checked. -/
def neverRun (ss : List Stmt) : Stmt := tried (nextCase :: ss) []

/-- The hidden variable that remembers which alternative matched, the `n`th
of the match whose hidden names start with `base`. -/
def choiceName (base : Name) (n : Nat) : Name := base ++ "|" ++ toString n

/-- The condition `e` of a test, with the values that it makes made first. -/
def BodyScope.condition (sc : BodyScope) (e : Expr) : LowerM Expr := do
  let e ← sc.lower .unknown (bindExpr sc.prog (← get).env e)
  pure (inferCond sc.prog (← get).env e)

/-- Adds the inferred statement `s`. -/
def addInferred (s : Stmt) : LowerM Unit := modify fun st => { st with done := s :: st.done }

mutual
/-- Adds the test `t`, which jumps to the next case where it fails. -/
def BodyScope.runTest (sc : BodyScope) (base : Name) : PatternTest → LowerM Unit
  | .holds _ _ e => do addInferred (.ifElse (← sc.condition e) [] [nextCase])
  | .either n ps qs => do
    let a ← asBlock do
      sc.runTests base ps
      if let some n := n then sc.emit (.assign (.var (choiceName base n)) (.bool true))
    let b ← asBlock do
      if let some n := n then sc.emit (.assign (.var (choiceName base n)) (.bool false))
      sc.runTests base qs
    addInferred (tried a b)
  | .reads h e ref => sc.emit (if ref then .refDecl h e else .decl h .unknown (some e))
  | .declares h t => sc.emit (.decl h t none)
  | .fills h _ e => sc.emit (.assign (.var h) e)

/-- Adds the tests `ts`, in order. -/
def BodyScope.runTests (sc : BodyScope) (base : Name) : List PatternTest → LowerM Unit
  | [] => pure ()
  | t :: ts => do sc.runTest base t; sc.runTests base ts
end

/-- Checks the tests `ts` together, before any of them runs. -/
def BodyScope.checkTests (sc : BodyScope) (base : Name) (ts : List PatternTest) : LowerM Unit := do
  addInferred (neverRun (← ts.mapM fun t => do pure (tried (← asBlock (sc.runTest base t)) [])))

/-- Reads again what the tests `ts` read, without the tests. -/
def BodyScope.runReads (sc : BodyScope) (base : Name) (ts : List PatternTest) : LowerM Unit :=
  ts.forM fun t => if t matches .reads .. | .declares .. then sc.runTest base t else pure ()

/-- The part that the first test of a case looks at, if other cases can share
it, with what it asks and its condition. -/
def CaseRow.shared? (r : CaseRow) : Option (Place × TestKey × Expr) :=
  match r.tests with
  | .holds p (some k) e :: _ => some (p, k, e)
  | _ => none

/-- Whether two tests ask the same kind of question, for a case or for a
literal. -/
def TestKey.alike : TestKey → TestKey → Bool
  | .case _, .case _ | .literal _, .literal _ => true
  | _, _ => false

/-- The question that the condition `e` of a test for a case asks, and what the
condition makes of the answer. -/
def caseQuestion : Expr → Expr × (Expr → Expr)
  | .binary .eq a k => (a, fun h => .binary .eq h k)
  | .unary .not a => (a, .unary .not)
  | a => (a, id)

/-- The case with its first test done. -/
def CaseRow.tested (r : CaseRow) : CaseRow := { r with tests := r.tests.drop 1 }

/-- The statements that try the cases `rows` in order, and jump to the next
case where none matches, with the numbers of those that can run. When
`certain` holds one of them matches: the last question is then
asked, as a use of the subject, but not decided on. `fuel` bounds the number
of tests and cases. `written` gives a test as one of a literal subject, if the subject is one. -/
def BodyScope.caseTree (sc : BodyScope) (base : Name) (written : Option (PatternTest → PatternTest)) (certain : Bool) :
    Nat → List CaseRow → LowerM (List Stmt × List Nat)
  | 0, _ | _, [] => pure ([nextCase], [])
  | fuel + 1, r :: rest => do
    let after (rest : List CaseRow) (a : List Stmt × List Nat) : LowerM (List Stmt × List Nat) := do
      if rest.isEmpty then return a
      let b ← sc.caseTree base written certain fuel rest
      pure ([tried a.1 b.1], a.2 ++ b.2)
    if r.tests.isEmpty then
      let a ← r.run
      if !r.fails then return (a, [r.number])
      return ← after rest (a, [r.number])
    match r.shared? with
    | some (p, k, _) =>
      let (group, others) := (r :: rest).span fun q => q.shared?.any fun (p', k', _) => p' == p && k.alike k'
      let keys := group.filterMap (·.shared?)
      let keys := keys.foldl (init := []) fun ks (_, k, e) => if ks.any (·.1 == k) then ks else ks ++ [(k, e)]
      let last := certain && others.isEmpty
      let outer ← get
      set { outer with done := [] }
      let checked := fun (keys : List (TestKey × Expr)) => sc.checkTests base (keys.map fun (_, e) => (written.getD id) (.holds p none e))
      let text := k matches .literal (.str _)
      if !text && (keys.length ≥ 2 || written.isSome) then checked keys
      let keys ← match k, keys with
        | .case _, (_, e) :: _ => do
          if last && keys.length == 1 then pure keys else
          let h : Name := base ++ "?" ++ toString outer.env.vars.length
          sc.emit (.decl h .unknown (some (caseQuestion e).1))
          pure (keys.map fun (k, e) => (k, (caseQuestion e).2 (.place (.var h))))
        | _, _ => pure keys
      let asked := (← get).done.reverse
      let rec chain : List (TestKey × Expr) → LowerM (List Stmt × List Nat)
        | [] => pure ([nextCase], [])
        | (k, e) :: ks => do
          let rows := group.filter fun q => q.shared?.any fun (_, k', _) => k' == k
          let outer ← get
          set { outer with done := [] }
          if text && written.isSome then checked [(k, e)]
          let c ← sc.condition e
          let yes ← sc.caseTree base written last fuel (rows.map (·.tested))
          let (block, ran) ← if ks.isEmpty && last then pure (.discard c :: yes.1, yes.2) else do
            let no ← chain ks
            pure ([.ifElse c yes.1 no.1], yes.2 ++ no.2)
          let first := (← get).done.reverse
          set outer
          pure (first ++ block, ran)
      let (block, ran) ← chain keys
      set outer
      after others (asked ++ block, ran)
    | none =>
      let mut ran := []
      let outer ← get
      set { outer with done := [] }
      if let some written := written then
        if r.tests.any (!· matches .reads .. | .declares ..) then sc.checkTests base ((r.tests.take 1).map written)
      let test := (r.tests.take 1).forM (sc.runTest base)
      if certain && rest.isEmpty && !(r.tests.head? matches some (.reads ..) | some (.declares ..)) then addInferred (tried (← asBlock test) []) else test
      let (block, n) ← sc.caseTree base written (certain && rest.isEmpty) fuel [r.tested]
      ran := n
      let first := (← get).done.reverse
      set outer
      after rest (first ++ block, ran)

end MojoGrimoire.Parse
