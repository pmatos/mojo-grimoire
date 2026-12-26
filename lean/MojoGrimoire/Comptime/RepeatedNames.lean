import MojoGrimoire.Comptime.Reach

/-!
Members of a struct that have one name, where one of them is a constant or a
parameter in brackets.
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core

/-- A name that the struct `sd` of `source` declares twice, where one of the two
is a constant or one of its parameters in brackets `params`. -/
def repeatedMember (source : Program) (sd : StructDecl) (params : List Name) : Option Name :=
  let constants := source.constants.flatMap fun c => if c.owner == some sd.name then c.name.splitOn ", " else []
  let others := sd.fields.map (·.1) ++ sd.methods.map (·.name)
  params.find? (constants ++ others).contains <|>
    constants.find? fun x => others.contains x || constants.count x > 1

/-- The name that the struct `sd` of the program with the parameters `params`
declares twice (`repeatedMember`), while its declarations are checked. -/
def repeatedOwn? (st : State) (sd : StructDecl) (params : List Name) : Option Name :=
  if !st.checking then none else
  let own := ((st.declaredMethods.lookup sd.name).map sd.methods.take).getD sd.methods
  repeatedMember st.source { sd with methods := own } params

/-- The fields that stand for the names that the struct `sd` of the program, or a
trait of it, declares twice, in the program that is checked: two of that name, or
after the others one whose type is that error. A copy of the struct for other
parameters has them too. -/
def repeatedFields (sd : StructDecl) (params : List Name) : M (List (Name × Ty)) := do
  let st ← get
  if !st.checking then return []
  if let some x := repeatedOwn? st sd params then return [(x, .int), (x, .int)]
  match (Check.conformedTraits st.source sd).findSome? (repeatedMember st.source · []) with
  | some x => pure [("$twice", .struct (← marked (.duplicate x)))]
  | none => pure []

/-- The name that the struct with parameters in brackets of which `t` is a copy
declares twice. The first use of a member of the type finds it. -/
def repeatedIn? (t : Ty) : M (Option Name) := do
  let .struct x := t | return none
  let st ← get
  let some (s, params) := st.structs.lookup x | return none
  if params.isEmpty then return none
  pure ((st.source.structs.find? (·.name == s)).bind (repeatedOwn? st · (params.map (·.1))))

end MojoGrimoire.Comptime
