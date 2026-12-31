import MojoGrimoire.Comptime.Program

/-!
What is checked of the constants of a declaration, or of the file, where they
are declared.
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- Checks the value `m` of the constant `c` against the traits that bound it,
if it is a type. -/
def checkBounded (c : CtConst) (m : Meaning) : M Unit := do
  let some ks := memberBounds (← get).source c | return
  let st ← get
  match m with
  | .type t => if let some k := ks.find? (!st.meetsHere t ·) then addError (.typeMismatch (.struct k) t)
  | .value _ t => if t != .unknown then addError (.typeMismatch (.struct "AnyType") t)
  | _ => pure ()

/-- Checks the constants of the declaration `owner`, or of the file, that
`chosen` tells. -/
def declaredConstants (r : Reader) (owner : Option Name) (names : List (Name × Meaning))
    (chosen : CtConst → Bool) : M Unit := do
  for c in (← get).source.constants do
    if c.owner == owner && chosen c then
      let name := owner.elim c.name (· ++ "." ++ c.name)
      let sc : Scope := { names, within := declScope name, static := true }
      let turn := owner.elim .file (Turn.member · c.before)
      if let some e := c.value then caught (checkUnpacked r sc c.name e) addError
      if c.sig == {} then
        for x in c.name.splitOn ", " do
          if let some m ← constantOf owner (owner.elim "" (· ++ ".")) names x then
            let f ← checkerOf r sc m
            setTurn f turn
            caught (do checkBounded c (← compute r sc m)) fun _ => pure ()
            modify fun st => { st with out := { st.out with
              order := st.out.order ++ (List.range st.out.funs.length).filterMap fun i =>
                if (st.out.funs[i]?).any (·.name == f) then some (Decl.func i) else none } }
          else if owner.isSome && (memberBounds (← get).source c).isNone then
            match c.bounds.findSome? (nameError (← get).out false) with
            | some e => addError e
            | none => caught (do addExtra (.decl "check__type" (← r.ty sc c.ty) none)) addError
      else ((← get).constantPlace name (owner.getD c.name)).elim id (seeing ·) do
        let params ← unknownParams r name c.sig names
        let facts ← declaredClaims r name c.sig params names []
        if let some e := c.value then
          caught (do
            let sc := { sc with names := params ++ names, facts }
            let t ← if c.ty == .unknown then pure c.ty else r.ty sc c.ty
            let _ ← declaredMeaning r sc c.ty t e) addError
      declareChecks (owner.getD c.name) turn

end MojoGrimoire.Comptime
