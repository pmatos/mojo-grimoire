import MojoGrimoire.Comptime.Names
import MojoGrimoire.Core.LibraryExtension

/-!
What the members of a struct are where code that a type parameter stands for, or
an initializer that has to find one, uses them (#2057).
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- The type `t` in the struct `sd` of the source with what each member that it
names stands for, `Self.Z` for `Self.E` where `comptime E = Self.Z`: a parameter is
inferred from an argument of the type of a member as from one of its own. -/
def heldMembers (p : Program) (sd : StructDecl) : Nat → Ty → Ty
  | 0, t => t
  | n + 1, t =>
    let names := (Ty.structNames t).filterMap fun s => do
      let [_, x] := s.splitOn "Self." | none
      let c ← p.constants.find? fun c => c.owner == some sd.name && c.name == x && c.sig.params.isEmpty
      let u ← match ← c.value with
        | .place (.field (.var "Self") y) => some (.struct s!"Self.{y}")
        | .call "$type" [.list u []] => some u
        | _ => none
      return (s, heldMembers p sd n u)
    if names.isEmpty then t else Ty.substStructs names t

/-- The name by which an extension names the type `t` of the library, also one that a text declares, such as a lock. -/
def State.libraryName? (st : State) (t : Ty) : Option Name :=
  let declared := match t with
    | .struct s => ((st.structs.lookup (heldStruct s)).map (·.1)).filter fun g => (libraryParams.lookup g).isSome
    | _ => none
  declared <|> Core.libraryName? t

/-- The extensions that may give the type named `s` of the program so far a trait. -/
def State.givenTo (st : State) (s : Name) : List Extension :=
  if st.givers.isEmpty then [] else
  let written := ((st.structs.lookup s).map (·.1)).getD s
  st.givers.filter (·.target == written)

/-- The bounds of `x`, if it is a parameter in brackets of the declaration of the source `p` that is, or was instantiated
as, the function `f` (`instanceIdent`). -/
def boundsIn? (p : Program) (f x : Name) : Option (List Name) :=
  let own (key : Name) := (((key.takeWhile (· != '#')).toString.splitOn ".").getLast?).getD key
  let f := own f
  let isOf (key : Name) : Bool := match f.dropPrefix? (own key) with
    | some rest => rest.isEmpty || rest.startsWith "__v"
    | none => false
  (p.signatures.findSome? fun (key, sig) => if isOf key then (sig.params.find? (·.name == x)).map (·.bounds) else none) <|>
    p.generics.findSome? fun (key, tps) => if isOf key then tps.lookup x else none

/-- What the member `k` of the type `t` is for the place that names it through the parameter `x` in brackets, or through one
of `Self`, where only an extension gives `t` the trait that asks for `k`, of several in the bounds of the parameter the
last by name: what the trait says of it (`tests/sweep/extensions-conform/README.md`). -/
def givenMember? (r : Reader) (sc : Scope) (x k : Name) (t : Ty) : M (Option Meaning) := do
  let st ← get
  let .struct s := t | return none
  let given := (st.givenTo s).flatMap (givenBounds st.source)
  if given.isEmpty then return none
  let isIt : Name × Meaning → Bool
    | (_, .type u) => u == t
    | _ => false
  let ofStruct : Option (List Name) := do
    let some (.type (.struct w)) := sc.names.lookup "Self" | none
    guard (x == "Self" && w != s)
    let (v, params) ← st.structs.lookup w
    let (y, _) ← params.find? isIt
    return ((((signature? st.source v).getD {}).params.find? (·.name == y)).map (·.bounds)).getD []
  let some bounds := ofStruct <|> boundsIn? st.source sc.within.name x | return none
  let some sd ← sourceStruct? ((st.structs.lookup s).elim s (·.1)) | return none
  let asking (ks : List Name) : List Name := ((conformedTraits st.source { sd with conformances := ks }).filter fun tr =>
    st.source.constants.any fun c => c.owner == some tr.name && c.name == k).map (·.name)
  let own := asking sd.conformances
  let told := ((asking bounds).mergeSort (· ≤ ·)).getLast?
  if (asking given).isEmpty || told.elim (!own.isEmpty) own.contains then return none
  -- The constant of the struct itself has a key of its own.
  (← promised { sd with name := s, conformances := given, methods := [] } k).mapM fun
    | .later key t e names within wrap => force r sc (.later ("given " ++ key) t e names within wrap)
    | m => pure m

/-- What the member `k` of what the place that starts with the name `x` names before it, which is `of`, is when it is `m`.
A literal member of a type parameter is a value of the type that the trait gives the member. While the program is
checked, it is what the trait says of it when an extension gives the trait. -/
def asPromised (r : Reader) (sc : Scope) (x k : Name) (of m : Meaning) : M Meaning := do
  let st ← get
  if st.checking then
    let .type t := of | return m
    return (← givenMember? r sc x k t).getD m
  if x == "Self" then return m
  let (.value e t, some (.type (.struct s))) := (m, sc.names.lookup x) | return m
  if (literalType? e).isNone then return m
  let some sd ← sourceStruct? ((st.structs.lookup s).elim s (·.1)) | return m
  let names := (conformedTraits st.source sd).map (some ·.name)
  let some c := st.source.constants.find? fun c => names.contains c.owner && c.name == k && c.ty != .unknown | return m
  let u ← r.ty { names := [("Self", .type (.struct s))], within := declScope s, static := true } c.ty
  if u == t then pure m else r.meaning sc u e

end MojoGrimoire.Comptime
