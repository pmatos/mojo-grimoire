import MojoGrimoire.Comptime.Scope

/-!
The functions that check compile-time code beside the bodies, such as the value
of a constant, and what tells when each has its turn among the declarations
(`MojoGrimoire.Check.Checks`).
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- Declares a function that holds the checks `ss` of compile-time code of the
declaration `owner`, with the turn `turn`, and gives its name and its index.
The name tells when `owner` is of a file that the main one imports
(`importedCheck`). -/
def declareCheck (owner : Name) (turn : Turn) (ss : List Stmt) : M (Name × Nat) := do
  let st ← get
  let i := st.out.funs.length
  let mark := st.source.mark
  let name := if isImported mark owner then importedCheck mark owner i else s!"checks__v{i}"
  let fd : FunDecl := ⟨name, [], .noneType, if ss.isEmpty then [.pass] else ss, none, false⟩
  set { st with
    out := { st.out with funs := st.out.funs ++ [fd] }
    owners := if owner == "" || isImported mark owner then st.owners else (name, owner) :: st.owners
    checks := { st.checks with turns := st.checks.turns ++ [(name, turn)] } }
  pure (name, i)

/-- Gives the function `f` that checks compile-time code the turn `turn`. -/
def setTurn (f : Name) (turn : Turn) : M Unit := modify fun st =>
  let turns := st.checks.turns.filter (·.1 != f) ++ [(f, turn)]
  { st with checks := { st.checks with turns } }

/-- Whether `e` calls a function that checks compile-time code. -/
def isCheck (e : Expr) : M Bool := do
  pure ((← get).checks.turns.any (e == .call ·.1 []))

/-- Runs `x`, which reads the part `part` of the declaration `site`, and notes
the checks that it needs: those of the constants, and one of its own for the
rest. -/
def noting {α : Type} (site : Site) (part : Name) (x : M α) : M α := do
  let before ← takeExtra
  let a ← x
  let extra ← takeExtra
  let st ← get
  let check : Stmt → Option Name
    | .expr (.call f []) => if st.checks.turns.any (·.1 == f) then some f else none
    | _ => none
  let rest := extra.filter fun s => (check s).isNone
  let who := match site with
    | .func i => ((st.out.funs[i]?).map (baseName ·.name)).getD ""
    | .method s _ | .init s _ | .fields s => s
  let own ← if rest.isEmpty then pure [] else do pure [(← declareCheck who .used rest).1]
  let fs := extra.filterMap check ++ own
  modify fun st => { st with
    extra := before
    checks := if fs.isEmpty then st.checks else { st.checks with needed := st.checks.needed ++ [((site, part), fs)] } }
  pure a

end MojoGrimoire.Comptime
