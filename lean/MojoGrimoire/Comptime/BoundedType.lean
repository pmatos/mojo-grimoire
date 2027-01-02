import MojoGrimoire.Parse.Generics
import MojoGrimoire.Parse.TraitDefaults
import MojoGrimoire.Core.StaticMethods

/-!
The type that a type parameter with bounds stands as.
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check

/-- The text of the function type `s`, which is not `thin`, as one that is. -/
def thinText (s : String) : String :=
  let step := fun ((d, done, out) : Nat × Bool × List Char) (c : Char) =>
    if done then (d, done, c :: out)
    else if c == '(' then (d + 1, false, c :: out)
    else if c == ')' && d == 1 then (0, true, "niht ".toList ++ c :: out)
    else if c == ')' then (d - 1, false, c :: out)
    else (d, false, c :: out)
  String.ofList (s.toList.foldl step (0, false, [])).2.2.reverse

/-- The function type whose trait has the name `k`. -/
def traitType? (k : Name) : Option Ty := do
  guard (isFunctionTrait k)
  let toks ← (Parse.lex (thinText k)).toOption
  let (t, _) ← ((Parse.annotation (10 * toks.length + 100)).run (Parse.textState k toks)).toOption
  match t with
  | .fn .. => some (Ty.substStructs [("Never", neverType)] t)
  | _ => none

/-- The type parameter `t` of the declaration `g` with the bounds `bs` as a
type of which only the bounds are known: it is made as `Defaultable` and the
initializers that its traits ask for say. -/
def boundedType (prog : Program) (g t : Name) (bs : List Name) : StructDecl :=
  let sd := Parse.archetype prog g t bs
  let names := boundNames prog (prog.structs.length + 1) bs
  let endless (fd : FunDecl) : FunDecl := { fd with body := [.whileLoop (.bool true) []] }
  -- Of methods that traits ask for alike, one is enough.
  let shape (m : FunDecl × Bool) := (m.1.name, m.2, m.1.params.map (·.ty))
  let asked := (conformedTraits prog sd).flatMap fun tr => tr.withStatics.map fun m =>
    (Parse.FunDecl.renameStruct tr.name sd.name m.1, m.2)
  let more := asked.foldl (init := sd.withStatics) fun ms m => if ms.any (shape · == shape m) then ms else ms ++ [m]
  let (inits, methods) := more.partition (·.1.name == "__init__")
  let inits := inits.map (endless ·.1) ++ if !names.contains "Defaultable" then [] else
    [endless ⟨"__init__", [⟨.out, "self", .struct sd.name⟩], .noneType, [], none, false⟩]
  { sd with
    copying := if names.contains "TrivialRegisterPassable" then .implicit else sd.copying
    registerPassable := names.contains "TrivialRegisterPassable"
    methods := methods.map (endless ·.1), statics := staticNames methods, required := []
    replacedInits := inits.dropLast, init := inits.getLast? }

end MojoGrimoire.Comptime
