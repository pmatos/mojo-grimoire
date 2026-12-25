import MojoGrimoire.Parse.EntryNeeds
import MojoGrimoire.Parse.Keywords
import MojoGrimoire.Parse.SliceKinds

/-!
The type that a written slice takes in a subscript of a struct (#2047).

`a:b` is a `Slice` or a `ContiguousSlice`, and `a:b:c` a `Slice` or a `StridedSlice`.
It is the one that a getter takes there. Neither is a better fit than the other, so a
subscript that fits a getter with each is ambiguous.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The parts of the slice named `m`, whose written ones are `args`, as the
`Slice` that they make. -/
def slicePart? (m : Name) (args : List Expr) : Option Expr :=
  (sliceOf m).map fun s => .call sliceMaker (sliceArgs (.place (.var "None")) s args)

/-- The value that the written slice `e` makes, if it is one: a `Slice`. -/
def writtenSlice? (e : Expr) : Option Expr :=
  match (splitKeyword e).2 with
  | .call f vs => if f == sliceMaker then some (.call f vs) else slicePart? f vs
  | _ => none

/-- The argument `e` with the value `v` in place of its own. -/
def withValue (e v : Expr) : Expr :=
  match (splitKeyword e).1 with
  | some x => keywordArg x v
  | none => v

/-- The type of the slice that `v` makes. -/
def madeSlice (v : Expr) : Ty :=
  match v with
  | .call f _ => if f == sliceMaker then sliceTy else .struct f
  | _ => .unknown

/-- Whether a parameter of one of `cs` takes one kind of slices only. -/
def takesKinds (cs : List Callee) : Bool :=
  cs.any fun c => c.params.any fun p => p.1.ty == .struct contiguousName || p.1.ty == .struct stridedName

/-- Whether the getter `c`, or the setter that is given `value` if there is one, whose
expression may be unknown, takes the indices `args`: each has a parameter,
which has the type of the slice that the index is, or one that the index fits. -/
def Callee.takesIndices (prog : Program) (env : TyEnv) (c : Callee) (value : Option (Option Expr)) (args : List Expr) : Bool :=
  let names := args.map fun a => (splitKeyword a).1
  let all := (c.spread names).params
  let ps := if value.isSome then all.dropLast else all
  let stored := match value, all.getLast? with
    | some (some e), some (p, _) => (argConversions (env.knownArg prog e) p).isSome
    | _, _ => true
  let taker (i : Nat) (x : Option Name) : Option Param :=
    match x with
    | some x => (ps.find? fun q => q.2.name == x).map (·.1)
    | none => ps[i]?.map (·.1)
  stored && (bindArgs (ps.map (·.2)) names) matches .ok _ && args.zipIdx.all fun (a, i) =>
    let (x, v) := splitKeyword a
    let t := madeSlice v
    match taker i x with
    | none => false
    | some p =>
      if (writtenSlice? a).isSome || t == .struct contiguousName || t == .struct stridedName then p.ty == t || p.ty == .unknown
      else (argConversions (env.knownArg prog v) p).isSome

/-- The indices `args` of a subscript that one of `cs` answers, with each slice as a value
of the type that it takes there. Where no getter has the types, a slice that none takes is
one of its own kind. -/
def chooseSlices (prog : Program) (env : TyEnv) (cs : List Callee) (value : Option (Option Expr)) (args : List Expr) :
    List Expr :=
  if !args.any (writtenSlice? · |>.isSome) then args else
  let plain := args.map fun e => ((writtenSlice? e).map (withValue e)).getD e
  let ts := cs.flatMap (·.params.map (·.1.ty))
  if !takesKinds cs then plain else
  let own (e : Expr) := (writtenSlice? e).elim e fun v => withValue e (ofKind ts v)
  let versions := args.foldr (init := [[]]) fun e rest =>
    match writtenSlice? e with
    | none => rest.map (e :: ·)
    | some v => rest.map (withValue e v :: ·) ++ rest.map (own e :: ·)
  match versions.filter fun as => cs.any (·.takesIndices prog env value as) with
  | [as] => as
  | [] => plain.zipIdx.map fun (e, i) =>
    let takers := cs.filterMap (·.params[i]?.map (·.1.ty))
    match (splitKeyword (own e)).2 with
    | .call f vs =>
      -- A slice without a step makes no `StridedSlice`.
      if f == contiguousName && takers.contains (.struct stridedName) && !takers.contains (.struct contiguousName) then
        withValue e (.call (noMatchName stridedName) vs)
      else own e
    | _ => own e
  | _ => plain.map fun e =>
    if (writtenSlice? e).isSome then withValue e (.call (ambiguousName "__getitem__") []) else e

end MojoGrimoire.Parse
