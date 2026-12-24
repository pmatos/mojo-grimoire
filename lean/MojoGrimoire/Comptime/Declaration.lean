import MojoGrimoire.Comptime.Program

/-!
What is checked of the constants of a declaration, or of the file, where they
are declared.
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- Checks the constants of the declaration `owner`, or of the file, that
`chosen` tells. -/
def declaredConstants (r : Reader) (owner : Option Name) (names : List (Name × Meaning))
    (chosen : CtConst → Bool) : M Unit := do
  for c in (← get).source.constants do
    if c.owner == owner && chosen c then
      let name := owner.elim c.name (· ++ "." ++ c.name)
      let sc : Scope := { names, within := declScope name, static := true }
      let turn := owner.elim .file (Turn.member · c.before)
      if c.sig.params.isEmpty then
        for x in c.name.splitOn ", " do
          if let some m ← constantOf owner (owner.elim "" (· ++ ".")) names x then
            let f ← checkerOf r sc m
            setTurn f turn
            modify fun st => { st with out := { st.out with
              order := st.out.order ++ (List.range st.out.funs.length).filterMap fun i =>
                if (st.out.funs[i]?).any (·.name == f) then some (Decl.func i) else none } }
      else
        let params ← unknownParams r name c.sig names
        let facts ← declaredClaims r name c.sig params names []
        if let some e := c.value then
          caught (do
            let sc := { sc with names := params ++ names, facts }
            let t ← if c.ty == .unknown then pure c.ty else r.ty sc c.ty
            let _ ← declaredMeaning r sc c.ty t e) addError
      declareChecks (owner.getD c.name) turn

end MojoGrimoire.Comptime
