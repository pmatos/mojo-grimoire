import MojoGrimoire.Comptime.Names

/-!
The values of a program's own types that stand for an index (#2047), in a program with
compile-time code: the index of an element of the library, and the arguments of `range`.
What reads them is a function with parameters in brackets (`Parse.indexerSource`), whose
instances only this pass makes. A program that uses no such value has none of them.
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- The operand `i` as an `Int`, by the function `f`, if its type is one of the program,
or a parameter, that conforms to `Indexer`. -/
def indexedOperand (r : Reader) (sc : Scope) (f : Name) (i : Expr) : M Expr := do
  if i matches .int _ then return i
  let e ← r.expr sc i
  let some t@(.struct _) ← typeOf sc e | return i
  if conformsTo (← get).out t "Indexer" then pure (.call f [i]) else pure i

/-- The index `i` of the place `q`, whose own compile-time code is read. -/
def ownIndex (r : Reader) (sc : Scope) (q : Place) (i : Expr) : M Expr := do
  if (findFun (← get).source "_element_index").isNone then return i
  match ← typeOf sc (.place q), indices? i with
  | some (.list _), none | some (.array ..), none | some (.listIter _ (.view _)), none =>
    indexedOperand r sc "_element_index" i
  | some .string, some [a] | some (.str _), some [a] =>
    match splitKeyword a with
    | (some x, e) => return indices [keywordArg x (← indexedOperand r sc "_one_index" e)]
    | _ => pure i
  | _, _ => pure i

/-- The arguments `args` of a call of `f`, which may be `range`. -/
def ownIndices (r : Reader) (sc : Scope) (f : Name) (args : List Expr) : M (List Expr) := do
  let p := (← get).source
  if f != "range" || (findFun p "_one_index").isNone || !builtinName p f || (sc.names.lookup f).isSome then
    return args
  args.mapM (indexedOperand r sc "_one_index")

end MojoGrimoire.Comptime
