import MojoGrimoire.Comptime.Program

/-!
What is checked of a declaration with compile-time code beside its bodies and
its parameters in brackets: its constants, and what its traits promise.
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- Notes an error unless what the constant `c` is, `m`, has each of the traits
after its `:`, when those are several. -/
def checkMemberBounds (c : CtConst) (m : Meaning) : M Unit := do
  let out := (← get).out
  match m with
  | .type t => if let some k := c.bounds.find? (!meetsBound out t ·) then addError (.typeMismatch (.struct k) t)
  | .value _ t => if !c.bounds.isEmpty && t != .unknown then addError (.typeMismatch (.struct "AnyType") t)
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
      if c.sig.params.isEmpty then
        for x in c.name.splitOn ", " do
          if let some m ← constantOf owner (owner.elim "" (· ++ ".")) names x then
            let f ← checkerOf r sc m
            setTurn f turn
            unless c.bounds.isEmpty do caught (do checkMemberBounds c (← compute r sc m)) fun _ => pure ()
            modify fun st => { st with out := { st.out with
              order := st.out.order ++ (List.range st.out.funs.length).filterMap fun i =>
                if (st.out.funs[i]?).any (·.name == f) then some (Decl.func i) else none } }
      else
        let params ← unknownParams r name c.sig names
        if let some e := c.value then
          caught (do
            let sc := { sc with names := params ++ names }
            let t ← if c.ty == .unknown then pure c.ty else r.ty sc c.ty
            let _ ← declaredMeaning r sc c.ty t e) addError
      declareChecks (owner.getD c.name) turn

/-- Whether a value of the type `t` can be destroyed: the elements of a list and of
an array too, and a value of the type of a parameter when its
bounds say so. -/
def destroyed (prog : Program) : Ty → Bool
  | .struct a => !isArchetype prog a ||
    conformsTo prog (.struct a) "Deinitable" || conformsTo prog (.struct a) "TrivialRegisterPassable"
  | .list t | .array t _ => destroyed prog t
  | _ => true

/-- Checks the struct `sd` against the constants that its traits promise: each
that has no value there needs one of its type in the struct. Each
field needs a type whose values can be destroyed. -/
def declaredPromises (r : Reader) (sd : StructDecl) : M Unit := do
  let { source, cut, .. } ← get
  let self := Ty.struct sd.name
  let sc : Scope := { names := [("Self", .type self)], within := declScope sd.name, static := true }
  for tr in conformedTraits source sd do
    for c in source.constants do
      if !cut && c.owner == some tr.name && c.value.isNone then
        let wrong : CheckError := .traitConformance sd.name tr.name
        match ← memberOf self c.name with
        | none => addError wrong
        | some m => caught (do
            match ← force r sc m with
            | .value _ t =>
              if c.bounds.isEmpty && (t == c.ty || c.ty matches .struct _ | .unknown) then pure () else reject sc wrong
            | .type t => if c.bounds.all (meetsBound (← get).out t) then pure () else reject sc wrong
            | _ => pure ()) fun e => if e == wrong then addError e else pure ()
  let out := (← get).out
  let some made := findStruct out sd.name | return
  if made.fields.any (!destroyed out ·.2) then
    addError (if made.deinit.isSome then .missingExplicitDestruction "self" else .recursiveStruct sd.name)

end MojoGrimoire.Comptime
