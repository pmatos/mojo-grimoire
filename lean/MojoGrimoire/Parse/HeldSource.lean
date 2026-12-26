import MojoGrimoire.Parse.Generics
import MojoGrimoire.Parse.Library
import MojoGrimoire.Parse.OptionalTypes
import MojoGrimoire.Parse.PointerOrigins

/-!
Structs of the library that a text declares and that hold pointers or views
(#1820).

`Set[StringSpan[o]]` holds views, so its struct has an origin parameter, and
each type in its text names that one. No text can write such a type where the
text stands for any type. So the text is read with a name of its own for each type, and
the types take the places of these names once it is read.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The name that stands for the type `x` of a text of the library until the text is read. -/
def sourceMark (x : Name) : Name := "$$" ++ x

/-- The struct `sd` named `s`, read from a text with a name (`sourceMark`) for each of its `types`, with
the types in the places of these names. -/
def markedDecl (prog : Program) (s : Name) (types : List (Name × Ty)) (sd : StructDecl) : StructDecl :=
  let σ : List (Name × Ty) := types.map fun (x, t) => (sourceMark x, t)
  -- A type that stands before arguments is the name of a call, and one before a dot that of a static method's.
  let made : Expr → Expr
    | .call f es => match σ.lookup f, es with
      | some (.num n), [e] => .unary (.cast n) e
      | some t, _ => if t matches .struct _ && !holdsPointer t && !isTupleTy t && !isOptionalTy t then .call (typeName t) es else .list t es
      | none, _ => match (calleeMethod f).bind fun (u, m, _) => (σ.lookup u).map (·, m) with
        | some (t, m) => .call (methodCallee (typeName t) m) es
        | none => .call f es
    | .method (.var x) m es => .method (.var ((σ.lookup x).elim x typeName)) m es
    | e => e
  let mapped := FunDecl.mapIn (Ty.substStructs σ) made
  let sd := { sd with
    name := s, fields := sd.fields.map fun (f, t) => (f, Ty.substStructs σ t)
    init := sd.init.map mapped, replacedInits := []
    methods := sd.methods.map mapped ++ sd.earlierInits.mapIdx fun i fd => { mapped fd with name := overloadName fd.name (i + 1) } }
  let all := { prog with structs := prog.structs ++ [sd], markers := if (slotsOf s).isEmpty then prog.markers else
    prog.markers ++ [(s, { refs := (slotsOf s).map fun o => (o, [⟨openRoot o, []⟩]) })] }
  { sd with init := sd.init.map (FunDecl.origins all), methods := sd.methods.map (FunDecl.origins all) }

/-- The struct named `s` that `source` declares (`fromSource`), whose `types` may hold pointers or views. -/
def holdingSource (prog : Program) (s : Name) (types : List (Name × Ty)) (texts : List (String × String))
    (source : String) : Option StructDecl :=
  if (slotsOf s).isEmpty then fromSource types texts source else
  (fromSource (types.map fun (x, _) => (x, .struct (sourceMark x))) texts source).map (markedDecl prog s types)

end MojoGrimoire.Parse
