import MojoGrimoire.Parse.EntryNeeds
import MojoGrimoire.Parse.InferExpr
import MojoGrimoire.Parse.SliceChoice

/-!
Values whose subscripts nothing can be stored into (#2047, #2056).

`q[i] = v` needs a getter and a setter, and a `q` that can change. A struct with a setter
alone, a dictionary whose entries cannot be destroyed and a new value that a getter gives have
no such place.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- Whether the element `q` of something, which a getter gives, has a setter alone: no subscript of
it is a place, and the error is that of reading one. -/
def onlyStores (prog : Program) (env : TyEnv) (q : Place) : Bool :=
  q matches .index .. && match (inferBase prog env q).ty with
    | some (.struct s) => (indexCallees prog s "__getitem__").isEmpty && !(indexCallees prog s "__setitem__").isEmpty
    | _ => false

/-- Whether `q` is an element that a getter gives as a new value and no setter takes back, of a
struct with a getter and a setter: a store into it is a call of that setter on a value that
cannot change. -/
def storesInValue (prog : Program) (env : TyEnv) (q : Place) : Bool :=
  let methods (p : Place) (m : Name) := match (inferBase prog env p).ty with
    | some (.struct s) => if isLibraryName s || isTupleName s then [] else indexCallees prog s m
    | _ => []
  match q with
  | .index r _ =>
    let gets := methods r "__getitem__"
    !gets.isEmpty && gets.all (·.cand.fd.origin.isNone) && (methods r "__setitem__").isEmpty &&
      !(methods q "__getitem__").isEmpty && !(methods q "__setitem__").isEmpty
  | _ => false

/-- Whether a store into a subscript of `q` finds nothing to call: `q` is a dictionary that lacks
`__setitem__`, since a key or a value cannot be destroyed (`unmetEntryMethod?`), or it has
that alone (`onlyStores`), or what it changes is no place (`storesInValue`). -/
def lacksStore (prog : Program) (env : TyEnv) (q : Place) : Bool :=
  ((inferBase prog env q).ty.bind (unmetEntryMethod? prog · "__setitem__")).isSome || onlyStores prog env q ||
    storesInValue prog env q

end MojoGrimoire.Parse
