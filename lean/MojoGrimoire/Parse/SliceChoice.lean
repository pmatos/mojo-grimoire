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

/-- Whether the index `e` is a written slice. -/
def isSliceIndex : Expr → Bool
  | .call f _ => f == sliceMaker || (sliceOf f).isSome
  | _ => false

/-- What the indices `values` that do not bind evaluate: a slice its written parts. -/
def evaluatedIndices (values : List Expr) : List Expr :=
  values.flatMap fun
    | .call f vs => if isSliceIndex (.call f vs) then vs.filter (! · matches .place (.var "None")) else [.call f vs]
    | e => [e]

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

/-- The getters or the setters, by the name `m`, of a struct `s`, without
the receiver among their parameters. One that the body does not see (`Program.hiding`) is none of them. -/
def indexCallees (prog : Program) (s m : Name) : List Callee :=
  let cs := throughValue (methodCallees prog s m)
  match cs.filter fun c => !c.params.any (·.1.ty == .struct unseenMark) with
  | [c] => [{ c with beside := c.beside || cs.length > 1 }]
  | seen => seen

/-- The indices `args` of a subscript of the struct `s`, with each slice as the value
that it is for the method `m` of `s`, or for its getters and setters together if it has
no such method (`chooseSlices`, #2047). -/
def slicesFor (prog : Program) (env : TyEnv) (s : Name) (args : List Expr) (m : Name := "__getitem__")
    (value : Option Expr := none) : List Expr :=
  if !args.any (writtenSlice? · |>.isSome) then args else
  let (gets, sets) := (indexCallees prog s "__getitem__", indexCallees prog s "__setitem__")
  let stores := !sets.isEmpty && (m == "__setitem__" || gets.isEmpty)
  chooseSlices prog env (if stores then sets else gets) (if stores then some value else none) args

/-- Whether the setters of `q` take other types of slices than its getters. -/
def slicesApart (prog : Program) (env : TyEnv) (q : Place) : Bool :=
  match (inferBase prog env q).ty with
  | some (.struct s) =>
    let (gets, sets) := (indexCallees prog s "__getitem__", indexCallees prog s "__setitem__")
    let taken (cs : List Callee) (last : Nat) := cs.map fun c => (c.params.take (c.params.length - last)).map (·.1.ty)
    !gets.isEmpty && !sets.isEmpty && takesKinds (gets ++ sets) && taken gets 0 != taken sets 1
  | _ => false

/-- The indices `args` of an assignment of `e` to a subscript of `q`, with each slice as the
value that it is for the setter. -/
def storedSlices (prog : Program) (env : TyEnv) (q : Place) (args : List Expr) (e : Expr) : List Expr :=
  match (inferBase prog env q).ty with
  | some (.struct s) => if slicesApart prog env q then slicesFor prog env s args "__setitem__" e else args
  | _ => args

/-- The slice `q[a:b:c]` of a struct as a subscript with one index, a `Slice`: one
that has several getters, or whose getter takes something else (#2047). -/
def sliceSubscript? (prog : Program) (env : TyEnv) (q : Place) (m : Name) (args : List Expr) : Option Place := do
  let e ← slicePart? m args
  let some (.struct s) := (inferBase prog env q).ty | none
  let t := some (Ty.struct s)
  let gets := indexCallees prog s "__getitem__"
  guard ((rangeType? (.struct s)).isNone && !isTupleName s && !isLibraryName s && !gets.isEmpty &&
    (gets.length > 1 || (takesSlice prog t "__getitem__").isNone || slicesApart prog env q))
  -- Where setters take other slices than getters, the statement tells which one is meant.
  pure (.index q (if slicesApart prog env q then e else (slicesFor prog env s [e]).headD e))

/-- The assignment or the augmented one `st` to a slice of a struct, as one to a
subscript with one index (`sliceSubscript?`), and one to `q[]`, as one to a subscript with
none. -/
def sliceTarget (prog : Program) (env : TyEnv) (st : Stmt) : Stmt :=
  let target : Place → Option Place
    -- `q[]` is read as a call of the getter.
    | .deref _ (.method q "__getitem__" []) => match (inferBase prog env q).ty with
      | some (.struct s) => if (indexCallees prog s "__setitem__").isEmpty then none else some (.index q (indices []))
      | _ => none
    | .deref _ (.method q m args) => sliceSubscript? prog env q m args
    | _ => none
  match st with
  | .assign p e => .assign ((target p).getD p) e
  | .expr (.call f [.place p, e]) => if (augOps.lookup f).isNone then st else .expr (.call f [.place ((target p).getD p), e])
  | st => st

end MojoGrimoire.Parse
