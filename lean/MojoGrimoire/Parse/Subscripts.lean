import MojoGrimoire.Parse.IndexerSource
import MojoGrimoire.Parse.SliceChoice
import MojoGrimoire.Parse.StoredFirst

/-!
The binding of the indices of a subscript to the parameters of the getter
and the setter (#1740).

`s[j=1, i=2]` binds its indices to `__getitem__` as a call does, except that
a positional one may follow a keyword. `s[i=2] = v` binds them to
`__getitem__` first, if the struct has one, and then to `__setitem__`, whose
last parameter takes `v`, keyword-only or not: an index of its name is an
error. `s[i=2] op= v` binds them to both too.

A subscript whose one index fills the one parameter of a getter that takes
it by position is a place like any other. Any other that is read is a call of
the method, and a place of its own where a member of it is used (`memberBase`,
#1599).
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- Why the indices of the names `names` do not bind to the only getter or
setter of `cs`, whose last parameter takes the value of an assignment when
`sets`; none when they bind or there are several. The value goes by keyword, beside which no `**e` may stand. -/
def misboundIndices (cs : List Callee) (names : List (Option Name)) (sets : Bool) :
    Option Misbinding :=
  match cs.map (·.spread names) with
  | [c] =>
    let ps := c.params.map (·.2)
    let value := if sets then ps.getLast?.map (·.name) else none
    if sets && names.contains (some keywordsMark) then some .unpack else
    if let some x := value.filter (names.contains <| some ·) then some (.unexpected x) else
    match bindArgs ps (names ++ (value.map some).toList) with
    | .error why => some why
    | .ok _ => none
  | _ => none

/-- Whether the only getter or setter of `cs` takes one index, and by
position too. -/
def oneIndex (cs : List Callee) (sets : Bool) : Bool :=
  match cs with
  | [c] => match c.params.map (·.2), sets with
    | [i], false | [i, _], true => i.kind != .keyword && !c.cand.static
    | _, _ => false
  | _ => false

/-- Whether the index `e` is a written slice. -/
def isSliceIndex : Expr → Bool
  | .call f _ => f == sliceMaker || (sliceOf f).isSome
  | _ => false

/-- What the indices `values` that do not bind evaluate: a slice its written parts. -/
def evaluatedIndices (values : List Expr) : List Expr :=
  values.flatMap fun
    | .call f vs => if isSliceIndex (.call f vs) then vs.filter (! · matches .place (.var "None")) else [.call f vs]
    | e => [e]

/-- The subscript of a value of the type `t` of the standard library, with the
indices `args`: the one index, or the callee that stands for the reason why
they do not bind; none when the model does not cover it or `t` is another
type. -/
def libraryIndex (t : Ty) (args : List Expr) : Option (Except Name Expr) :=
  let (names, values) := (args.map splitKeyword).unzip
  -- No type of the library takes a slice among several indices.
  if values.any isSliceIndex && names.length > 1 then some (.error (noMatchName "__getitem__")) else
  match names, values with
  | [none], [e] => some (.ok e)
  | _, _ => match bindLibrary (libraryGetter t) "__getitem__" names values fun _ => false with
    -- The model reads no byte of a String.
    | some ("__getitem__", [e], _) => if t matches .string | .str _ then none else some (.ok e)
    | some (f, _, _) => some (.error f)
    | none => none

/-- The place that the subscript of the text `q` by a unit is, whose one index
`args` gives by keyword (#1820): what the method that gives the view of that
part gives. No getter takes a step, and that of a `String` no
slice of graphemes, and a method named without a call is no index. -/
def textSubscript (prog : Program) (env : TyEnv) (q : Place) (args : List Expr) : Option Place := do
  let [arg] := args | none
  let (some x, i) := splitKeyword arg | none
  let unit ← TextUnit.ofName x
  let t := (inferBase prog env q).ty
  guard (textTy t || viewsText t)
  let part (m : Name) (vs : List Expr) := Place.deref "$refPart" (.method q m vs)
  let r := inferExpr prog env .unknown i
  if isMethodRef r.1 then return part (noMatchName "__getitem__") []
  if unsettled r.1 then return .deref "$refPart" (unsettledElement r).1
  let item := part (textItemMethod unit) [intIndex .int (indexedBy prog "_one_index" (i, r.2), r.2)]
  let .call f vs := i | return item
  let some s := sliceOf f | return item
  let rs := vs.map (inferExpr prog env .unknown)
  if rs.any fun r => isMethodRef r.1 then return part (noMatchName "__getitem__") []
  let ts := rs.map (·.2)
  let bound : SlicePart → Option Ty → TextBound
    | .absent, _ => .absent
    | _, some .noneType => .none
    | _, some (.struct "Optional[Int]") => .optional
    | _, some .int | _, none => .given
    | _, _ => .unfit
  let first := bound s.start (ts.headD none)
  let last := bound s.stop ((if s.start == .absent then ts else ts.drop 1).headD none)
  if s.step != .absent || unit == .grapheme && textTy t then return part (noMatchName "__getitem__") vs
  return part (textSliceMethod unit first last) vs

/-- The index `e` of an element of the type `t` of the library as an `Int`, if it is a
value of a type of the program that stands for one (#2047). -/
def elementIndex (prog : Program) (env : TyEnv) (t : Ty) (e : Expr) : Expr :=
  if !(t matches .list _ | .array .. | .listIter ..) || (findFun prog "_element_index").isNone then e else
  indexedBy prog "_element_index" (e, (inferExpr prog env .unknown e).2)

/-- The place that the subscript of `q` with the indices `args` is, whose
own calls are bound: of the one index `args` gives, when the getter or the
standard library takes one, or nothing takes any; and otherwise of all of
them (`indices`). An index that does not bind names the reason. -/
def bindIndices (prog : Program) (env : TyEnv) (q : Place) (args : List Expr) : Place :=
  if let some p := textSubscript prog env q args then p else
  -- A text for C has no elements, whatever is in the brackets.
  if (inferBase prog env q).ty.any isForeignText then .index q (.int 0) else
  let args := match (inferBase prog env q).ty with
    | some (.struct s) => slicesFor prog env s args
    | _ => args
  let (names, values) := (args.map splitKeyword).unzip
  let kept := Place.index q (indices args)
  match (inferBase prog env q).ty, values with
  | some t, values =>
    if !(libraryGetter t).isEmpty then match libraryIndex t args with
      | some (.ok e) => .index q (elementIndex prog env t e)
      | some (.error f) => .index q (.call f (evaluatedIndices values))
      | none => kept
    else match t, values with
    | .struct s, values =>
      let cs := indexCallees prog s "__getitem__"
      -- A variant takes one type (#2059), and a tuple one number.
      let extra : Option Misbinding := match names with
        | _ :: _ :: _ => if isVariantName s || isTupleName s then some .extra else none
        | [some x] => if isTupleName s then some (.unexpected x) else none
        | _ => none
      match extra <|> misboundIndices cs names false, values with
      | some why, _ => .index q (.call (misboundCallee why) values)
      | none, [e] => if oneIndex cs false || cs.isEmpty then .index q e else kept
      | none, e :: _ => if cs.isEmpty then .index q e else kept
      | none, [] => kept
    | .bool, e :: _ => .index q e
    | _, [e] =>
      if names == [none] || (namesPlaces t || t == .unknown) && names == [some "unsafe_offset"] then .index q e else kept
    | _, _ => kept
  | none, e :: _ => match q with
    -- The brackets of a function hold its type arguments.
    | .var f => if (findFun prog f).isSome || (prog.generics.lookup f).isSome then kept
        else .index q e
    | q => .index q e
  | _, _ => kept

/-- The place `p`, whose own calls are bound, where a member of it is used: a
subscript with several indices of a struct holds an index for each parameter
of the getter, and names the getter and the setter that take them
(`indicesFor`). It stays as it is when more than one declaration takes the indices,
or when the getter and the setter do not take the same ones, or take none. -/
def memberBase (prog : Program) (env : TyEnv) (p : Place) : Place :=
  let bound? : Option Place := do
    let .index q i := p | none
    let args ← indices? i
    guard !args.isEmpty
    let some (.struct s) := (inferBase prog env q).ty | none
    let (names, values) := (args.map splitKeyword).unzip
    let (gets, sets) := (indexCallees prog s "__getitem__", indexCallees prog s "__setitem__")
    let own (cs : List Callee) (names : List (Option Name)) (values : List Expr) : Option (List Nat × Name × List Expr) := do
      let [c] := cs.filter fun c => (bindArgs ((c.spread names).params.map (·.2)) names).toOption.isSome | none
      let .call f vs := bindTo prog env [c] names values (Thunk.mk fun _ => []) | none
      pure ((calleeTurns f).1, calleeName f, vs)
    let single : Option Place := do
      let (turns, getter, vs) ← own gets names values
      -- One of several is called only where its types fit.
      if gets.length > 1 then
        if let .noneFit := bindTo prog env gets names values (Thunk.mk fun _ => values.map (env.knownArg prog)) then none
      let mut setter := "__setitem__"
      if !sets.isEmpty then
        let named := sets.map fun c =>
          (c, names ++ [some ((c.params.getLast?.map (·.2.name)).getD "")])
        let [(c, names)] := named.filter fun (c, names) => (own [c] names (values ++ [.int 0])).isSome | none
        let (_, h, ws) ← own [c] names (values ++ [.int 0])
        guard (ws == vs ++ [.int 0] && pairedMethod prog setterFor (methodCallee s getter) == some (methodCallee s h))
        setter := h
      pure (.index q (.call (indicesFor turns getter setter) vs))
    single <|> do
      -- One of several that take the indices is chosen by the types.
      guard ((gets.length > 1 || sets.length > 1) && !gets.isEmpty)
      -- A setter that gathers its indices takes them in another shape.
      guard !(sets.any (·.params.any (·.2.takesMany)))
      let .method _ g vs := bindMethod prog env q "__getitem__" args | none
      guard (g == "__getitem__" && args.length > 1 && vs == args)
      pure (.index q (.call boundIndicesCall values))
  bound?.getD p

/-- The call of `f`, which stands for the reason why the indices `values` do
not bind to the getter of the place `q`. -/
def misfitIndices (q : Place) (f : Name) (values : List Expr) : Expr :=
  let values := evaluatedIndices values
  if (misbinding? f).isSome then .call f values else .method q f values

/-- The value of the attribute `x` of the place `q` that a method answers: a
place, or a plain call of `__getattr__` where nothing writes it and the call
has one of several declarations to choose, is an instance, or is static. -/
def readAttribute (prog : Program) (env : TyEnv) (q : Place) (x : Name) : Expr :=
  match (inferBase prog env q).ty with
  | some (.struct s) =>
    let gets := methodCallees prog s "__getattr__"
    if (methodCallees prog s "__setattr__").isEmpty && (gets.length > 1 || gets.any (·.cand.static)) then
      bindMethod prog env q "__getattr__" [.str x]
    else .place (.index q (attributeIndex x))
  | _ => .place (.index q (attributeIndex x))

/-- The value of the place `p`, whose own calls are bound: a call of the
getter when the subscript does not have the one index that the getter takes
by position. When the struct has a setter, it stays a place (`memberBase`),
which is read late as any other subscript is. -/
def readIndices (prog : Program) (env : TyEnv) (p : Place) : Expr :=
  match p with
  | .deref "$refPart" e => e
  | .index q (.call f vs) =>
    if let some x := attribute? (.call f vs) then readAttribute prog env q x else
    if isNoMatchName f && markedBaseName f == "__getitem__" then misfitIndices q f vs else
    let bound := memberBase prog env p
    match indices? (.call f vs), (inferBase prog env q).ty with
    | some args, some (.struct s) =>
      if bound != p && !(indexCallees prog s "__setitem__").isEmpty then .place bound else
      match bindMethod prog env q "__getitem__" args with
      | .method q g vs => match boundName? g with
        | some g => .call (boundCallee (methodCallee s g)) (.place q :: vs)
        | none => if g == "__getitem__" && (methodCallees prog s g).length == 1 then .call (methodCallee s g) (.place q :: vs)
          -- One of several is chosen by the types, and beside a setter it is read late too.
          else if g == "__getitem__" && args.length > 1 && !(indexCallees prog s "__setitem__").isEmpty then
            .place (.index q (.call boundIndicesCall vs))
          else .method q g vs
      | e@(.call g _) =>
        -- The model reads no subscript late whose arguments have turns.
        let late := !(calleeTurns ((boundName? g).getD g)).1.isEmpty &&
          !(methodCallees prog s "__setitem__").isEmpty
        if late then .place p else e
      | e => e
    | _, _ => .place p
  | p => .place p

/-- The call that stands for the reason why the indices `values`, with the
names `names`, do not bind to one of the getters `gets` or, once the assigned
value `e` is known, to one of the setters `sets`; none when they bind. -/
def misfit? (gets sets : List Callee) (names : List (Option Name)) (values : List Expr)
    (e : Expr) : Option Expr :=
  match misboundIndices gets names false, misboundIndices sets names true with
  | some why, _ => some (.call (misboundCallee why) values)
  | none, some why => some (.call (misboundCallee why) (values ++ [e]))
  | none, none => none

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

/-- The assignment of `e` to the subscript of `q` with the indices `args`,
all of whose own calls are bound. -/
def storeIndices (prog : Program) (env : TyEnv) (q : Place) (args : List Expr) (e : Expr) : Stmt :=
  let args := match (inferBase prog env q).ty with
    | some (.struct s) => slicesFor prog env s args "__setitem__" e
    | _ => args
  let (names, values) := (args.map splitKeyword).unzip
  match (inferBase prog env q).ty with
  | some t =>
    if !(libraryGetter t).isEmpty then match libraryIndex t args with
      | some (.error f) => .expr (misfitIndices q f values)
      | _ => .assign (bindIndices prog env q args) e
    else match t with
    | .struct s =>
      if let some f := unmetEntryMethod? prog t "__setitem__" then .expr (.call f (args ++ [e])) else
      let (gets, sets) := (indexCallees prog s "__getitem__", indexCallees prog s "__setitem__")
      if gets.isEmpty then .assign (if values.isEmpty then .index q e else bindIndices prog env q args) e else
      if listMisfits prog env gets args then .expr (.method q "__getitem__" args) else
      match misfit? gets sets names values e, sets, values with
      | some call, _, _ => .expr call
      | none, [c], values =>
        let valueTy := (c.params.getLast?.map (·.1.ty)).getD .unknown
        if slicesApart prog env q && gets.any (·.cand.fd.result == valueTy) then
          .expr (bindMethod prog env q "__setitem__" (args ++ [e])) else
        if values.length == 1 && oneIndex gets false && oneIndex sets true then
          .assign (.index q (values.headD e)) e else
        let p := memberBase prog env (.index q (indices args))
        if p != .index q (indices args) then .assign p e else
        let value := (c.params.getLast?.map (·.2.name)).getD ""
        (storedFirst? prog env q args sets e).getD <|
        .expr (bindMethod prog env q "__setitem__" (args ++ [keywordArg value e]))
      | none, [], i :: _ =>
        -- With no setter, only a reference that the getter returns is assigned to.
        if gets.all (·.cand.fd.origin.isNone) then .assign (.index q i) e
        else .assign (memberBase prog env (bindIndices prog env q args)) e
      | none, _, _ => (storedFirst? prog env q args sets e).getD <|
        match names.any (·.isSome) || sets.any (·.params.getLast?.any (·.2.kind == .keyword)), (sets.map fun c => (c.params.getLast?.map (·.2.name)).getD "").eraseDups with
        | true, [value] => .expr (bindMethod prog env q "__setitem__" (args ++ [keywordArg value e]))
        | _, _ => .assign (bindIndices prog env q args) e
    | _ => .assign (bindIndices prog env q args) e
  | none => .assign (bindIndices prog env q args) e

/-- The struct value and the indices that the place `p` names, when an augmented
assignment to it has a getter or a setter to choose, or neither takes an index. A getter
that returns a reference needs no setter. -/
def manyParts? (prog : Program) (env : TyEnv) (p : Place) : Option (Place × List Expr) := do
  let .index q i := p | none
  let some (.struct s) := (inferPlace prog env q).ty | none
  guard ((attribute? i).isNone && !isLibraryName s && !isTupleName s && (rangeType? (.struct s)).isNone)
  let args := match i with
    | .call f vs => if isBoundIndices f then vs else (indices? i).getD [i]
    | i => [i]
  let (gets, sets) := (indexCallees prog s "__getitem__", indexCallees prog s "__setitem__")
  guard (!gets.isEmpty && !sets.isEmpty && gets.all (·.cand.fd.origin.isNone))
  guard (gets.length > 1 || sets.length > 1 || args.isEmpty)
  return (q, args)

/-- The augmented assignment, by the operator `op` and its callee `f`, of `e`
to the subscript of `q` with the indices `args`, all of whose own calls are
bound. With several indices, none of which does anything but give a value, it
stores what the operator gives for the value that the getter gives, which must
be a number. A reference that the getter returns is changed itself. An index
that does something is evaluated once (`BodyScope.lowerStmt`). -/
def augmentIndices (prog : Program) (env : TyEnv) (f : Name) (op : BinOp) (q : Place)
    (args : List Expr) (e : Expr) : Stmt :=
  let args := match (inferBase prog env q).ty with
    | some (.struct s) => slicesFor prog env s args
    | _ => args
  let (names, values) := (args.map splitKeyword).unzip
  let place := bindIndices prog env q args
  let augmented (p : Place) : Stmt := .expr (.call f [.place p, e])
  match (inferBase prog env q).ty with
  | some t =>
    if !(libraryGetter t).isEmpty then match libraryIndex t args with
      | some (.error f) => .expr (misfitIndices q f values)
      | _ => augmented place
    else match t with
    | .struct s =>
      let (gets, sets) := (indexCallees prog s "__getitem__", indexCallees prog s "__setitem__")
      match misfit? gets sets names values e with
      | some call => .expr call
      | none =>
        -- One of several is chosen once the operands are evaluated.
        if (gets.length > 1 || sets.length > 1) && !sets.isEmpty && gets.all (·.cand.fd.origin.isNone) then augmented place else
        let old := readIndices prog env place
        let number := (inferExpr prog env .unknown old).2.any (·.isNum)
        let bound := memberBase prog env place
        if number && bound != place then augmented bound
        else if old matches .call .. && number && values.all (env.early prog · != .effect) then
          storeIndices prog env q args (.binary op old e)
        else augmented bound
    | _ => augmented place
  | none => augmented place

end MojoGrimoire.Parse
