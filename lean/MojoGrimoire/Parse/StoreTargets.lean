import MojoGrimoire.Parse.EntryNeeds
import MojoGrimoire.Parse.InferExpr
import MojoGrimoire.Parse.SliceChoice

/-!
Subscripts that nothing can be stored into (#2047, #2056).

`q[i] = v` needs a getter and a setter, and a `q` that can change. A struct with a setter
alone, a dictionary whose entries cannot be destroyed and a new value that a getter gives have
no such place. Nor has a list's literal as an index that takes plain values, when it holds a struct (#1753).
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

/-- The read of the subscript of the value `q` of the struct `s` with the indices `args` where none, or more than one, of its
getters `gets` takes them: a store asks for the getter first, though it calls the setter alone. The check of the
call finds that of a lone getter, unless the struct has one that the body does not see (`Program.hiding`). -/
def misread? (prog : Program) (env : TyEnv) (s : Name) (gets : List Callee) (q : Place) (args : List Expr) : Option Expr := do
  let read := bindMethod prog env q "__getitem__" args
  if gets.length > 1 || gets.any (·.beside) then
    match (inferExpr prog env .unknown read).1 with
    | .call f _ | .method _ f _ => if isNoMatchName f || isAmbiguousName f then some read else none
    | _ => none
  else
    let hidden (m : Name) : Bool := m.startsWith "__getitem__" && m.endsWith (unseenName prog.mark "")
    guard (!prog.mark.isEmpty && (findStruct prog s).any (·.methods.any (hidden ·.name)) && args.all fun a => (splitKeyword a).1.isNone)
    match pickOverload prog ((.place q :: args).map (env.knownArg prog)) (gets.map (·.cand)) true with
    | .noneFit => some read
    | _ => none

/-- The indices of the subscript `q[i]` that is assigned to, when they choose among declarations or are bound to
the parameters of one: several (`indices?`), or the one index where the getters of the struct of `q` give values, it has
no setter, and there are several getters or one that may take more. -/
def storedIndices? (prog : Program) (env : TyEnv) (q : Place) (i : Expr) : Option (List Expr) :=
  indices? i <|> match (inferBase prog env q).ty with
    | some (.struct s) =>
      let gets := indexCallees prog s "__getitem__"
      if (gets.length > 1 || gets.any (·.params.length > 1)) && gets.all (·.cand.fd.origin.isNone) && (indexCallees prog s "__setitem__").isEmpty
      then some [i] else none
    | _ => none

/-- Whether the index `i` is a literal of a list that holds a struct of the program, where the one getter
takes plain values. Its error is first (#1753). -/
def listMisfits (prog : Program) (env : TyEnv) (gets : List Callee) (i : List Expr) : Bool :=
  match gets, i with
  | [g], [.list _ es] => match g.params.head?.map (·.1.ty) with
    | some (Ty.list t) => (t matches .int | .num _ | .bool | .string) && es.any fun e =>
      (inferExpr prog env t e).2.any fun
        | .struct s => (findStruct prog s).isSome && !isLibraryName s
        | _ => false
    | _ => false
  | _, _ => false

/-- Whether the index `i` of the subscript `q[i]` is such a literal, for the getter of `q` (`listMisfits`). -/
def listMisfit (prog : Program) (env : TyEnv) (q : Place) (i : Expr) : Bool :=
  i matches .list .. && match (inferBase prog env q).ty with
    | some (.struct s) => listMisfits prog env (indexCallees prog s "__getitem__") [i]
    | _ => false

end MojoGrimoire.Parse
