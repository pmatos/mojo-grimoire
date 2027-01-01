import MojoGrimoire.Comptime.Members
import MojoGrimoire.Comptime.Names
import MojoGrimoire.Comptime.Slots
import MojoGrimoire.Check.FreeFunctions
import MojoGrimoire.Print.Source

/-!
The names of the bodies of a program.

What the check of a declaration finds about a call holds for every copy of the body
that the program runs, so a body and its copies have one name. The default method
of a trait is checked once, for a type of which only the trait is known, and each
struct that takes it has a copy (`tests/sweep/defaults/README.md`).
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- The function that stands for the default method `fd` of one of the traits of the
struct `sd` (`defaultName`), if `fd` is one that `sd` takes. -/
def takenDefault? (p : Program) (sd : StructDecl) (fd : FunDecl) : Option Name :=
  if sd.trait then none else
  (conformedTraits p sd).findSome? fun tr => tr.methods.zipIdx.findSome? fun (gd, k) => do
    guard (gd.name == fd.name && !tr.requires gd && (FunDecl.renameStruct tr.name sd.name gd).body == fd.body)
    pure (defaultName tr.name gd.name k)

/-- The name of the body of `fd` at the place `slot`, where `within` is the declaration there. That of
a function inside another is its number in the program, as each copy has a name of its own. -/
def bodyName (st : State) (slot : Slot) (within fd : FunDecl) : String :=
  let owner := ((slot.owner st.out).bind fun x => st.structs.lookup x).elim "" (·.1)
  let inner := ((st.envs.lookup (if owner == "" then fd.name else owner)).getD {}).number
  if inner != 0 then s!"{inner} {if owner == "" then "" else fd.name}" else
  let taken := (st.source.structs.find? (·.name == owner)).bind fun sd => takenDefault? st.source sd fd
  if isDefaultName within.name then within.name else taken.getD <|
    s!"{owner}.{fd.name}({", ".intercalate ((fd.params.filter (·.name != "self")).map (Print.tyText ·.ty))})"

/-- The declaration of the source whose body the task `t` is, whose name is `body` (`bodyName`), and the numbers of
the extensions that it does not see. A nested function sees what the one around it does. In a copy of a body that has
parameters, a value of one has what an extension with a trait gives its type (`State.hiddenFrom`). -/
def State.sight (st : State) (t : Task) (body : String) : Name × List Nat :=
  if st.source.mark.isEmpty then (t.source.name, []) else
  let owner := (t.slot.owner st.out).getD ""
  let source := st.source
  let nth (fds : List FunDecl) (k : Nat) : Option Name := do
    guard ((fds[k]?).any (·.name == t.source.name))
    pure (overloadName t.source.name ((fds.take k).countP (·.name == t.source.name)))
  let inits (sd : StructDecl) := (sd.replacedInits ++ sd.init.toList).filter (·.name == "__init__")
  let written : Option Name :=
    if isDefaultName body then some body else
    if t.key != "" then some t.key else
    match st.structs.lookup owner, t.slot with
    | some (s, _), slot =>
      let m := (source.structs.find? (·.name == s)).bind fun sd => match slot with
        | .method _ k => nth sd.methods k
        | .replaced _ k => overloadName "__init__" ((sd.replacedInits.take k).countP (·.name == "__init__"))
        | .init _ => overloadName "__init__" ((inits sd).length - 1)
        | _ => none
      some (s ++ "." ++ m.getD t.source.name)
    | none, .func k => if st.checking then nth source.funs k else none
    | none, _ => if (findStruct st.out owner).any (·.archetype) then some (owner ++ "." ++ t.source.name) else none
  match written with
  | none => (st.place, st.unseen)
  | some key =>
    (key, st.hiddenFrom key (isDefaultName key))

end MojoGrimoire.Comptime
