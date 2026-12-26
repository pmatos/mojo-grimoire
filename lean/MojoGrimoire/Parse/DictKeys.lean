import MojoGrimoire.Parse.DictLoops
import MojoGrimoire.Parse.Functions

/-!
`Dict.fromkeys(xs, v)` (#1770): the dictionary from each element of the iterable
`xs` to a copy of `v`. A text of the library makes it, one for each type of `xs`
(`MojoGrimoire.Parse.functionSource`): it takes the elements out of an iterable
that is given to it, and copies those of one that it borrows. An iterator or an optional
value becomes a list first (`TyEnv.keysListed?`). The type before
the call gives the types of the keys and the values, `Dict[K, V].fromkeys`, or a
value of it does. After `Dict` alone the elements and `v` do.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The type of the elements that a loop over a value of the type `t` gives, where
it is a list, an array, a dictionary, a set, a deque or a range. -/
def iteratedType? (prog : Program) (t : Ty) : Option Ty :=
  match t with
  | .list u | .array u _ => some u
  | _ => (dictTypes? prog t).map (·.1) <|> setType? prog t <|> sequenceType? prog t <|> (rangeType? t).map fun _ => .int

/-- The list of what the iterator or the optional value `r` gives, unless the program sees
how often such an element is copied or moved. -/
def TyEnv.keysListed? (prog : Program) (env : TyEnv) (r : TypedArg) : Option (Ty × TypedArg) := do
  let t ← r.2
  guard (isIteratorTy t || isOptionalTy t)
  let args := Thunk.pure [r]
  let (e, some (.list k)) ← env.iterValue? prog "List" args <|> elementsConversion prog "List" args | none
  let seen := match k with
    | .struct s => (findStruct prog s).any fun sd => sd.copyInit.isSome || sd.moveInit.isSome
    | _ => false
  guard !seen
  return (k, e, some (.list k))

/-- The call `p.fromkeys(xs, v)`, where `p`, of the type `t`, is a dictionary or
the name of its type, and `typed` gives the arguments. The elements must have
the type of the keys, and `v` must fit that of the values. -/
def TyEnv.fromKeys? (prog : Program) (env : TyEnv) (p : Place) (t : Option Ty) (m : Name)
    (typed : Thunk (List TypedArg)) : Option (Expr × Option Ty) := do
  guard (m == "fromkeys")
  let named : Option Name := match p with
    | .var x => if (env.lookup x).isNone then some x else none
    | _ => none
  let bare := named == some "Dict" && builtinName prog "Dict"
  let owner := t.filter isDictTy <|> (named.map Ty.struct).filter isDictTy
  guard (bare || owner.isSome)
  let misfit : Expr × Option Ty :=
    (.call (noMatchName (methodCallee ((owner.map typeName).getD "Dict") m)) (typed.get.map (borrowedTransfer ·.1)), none)
  let [keys, value] := typed.get | return misfit
  let some row := materialized keys.1 keys.2 <|> keys.2 | return misfit
  let known := (iteratedType? prog row).map fun k =>
    -- A range gives its numbers to a list, whose copies no program sees.
    if (rangeType? row).isSome then (Ty.list k, k, ((.listInit k [keys.1], some (.list k)) : TypedArg)) else (row, k, keys)
  let some (row, k, keys) := known <|> (env.keysListed? prog keys).map fun (k, r) => (.list k, k, r) | return misfit
  let v := (materialized value.1 value.2).getD .unknown
  let dict := owner.getD (.struct (appliedName "Dict" [Print.tyText k, Print.tyText v]))
  -- The struct of a type that no annotation names is there in the next round.
  let (kt, vt) := (dictTypes? prog dict).getD (k, v)
  let copies := keyTy prog kt && copyingOf prog kt != .none && copyingOf prog vt != .none
  let some e := if kt == k && copies then argumentFor prog env vt value else none | return misfit
  let own := !(keys.1 matches .place _) && !env.refResult prog keys.1
  let f := functionName (if own then "dictOfOwn" else "dictOf") ([row, k, vt, dict].map Print.tyText)
  pure (.call f [if own then keys.1 else borrowedTransfer keys.1, e], some dict)

end MojoGrimoire.Parse
