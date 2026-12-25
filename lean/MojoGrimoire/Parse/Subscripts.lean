import MojoGrimoire.Parse.IndexerSource
import MojoGrimoire.Parse.SliceChoice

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
`sets`; none when they bind or there are several. -/
def misboundIndices (cs : List Callee) (names : List (Option Name)) (sets : Bool) :
    Option Misbinding :=
  match cs.map (·.spread names) with
  | [c] =>
    let ps := c.params.map (·.2)
    let value := if sets then ps.getLast?.map (·.name) else none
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

/-- The getters or the setters, by the name `m`, of a struct `s`, without
the receiver among their parameters. -/
def indexCallees (prog : Program) (s m : Name) : List Callee :=
  throughValue (methodCallees prog s m)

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

/-- The subscript of a value of the type `t` of the standard library, with the
indices `args`: the one index, or the callee that stands for the reason why
they do not bind; none when the model does not cover it or `t` is another
type. -/
def libraryIndex (t : Ty) (args : List Expr) : Option (Except Name Expr) :=
  let (names, values) := (args.map splitKeyword).unzip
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
slice of graphemes. -/
def textSubscript (prog : Program) (env : TyEnv) (q : Place) (args : List Expr) : Option Place := do
  let [arg] := args | none
  let (some x, i) := splitKeyword arg | none
  let unit ← TextUnit.ofName x
  let t := (inferBase prog env q).ty
  guard (textTy t || viewsText t)
  let part (m : Name) (vs : List Expr) := Place.deref "$refPart" (.method q m vs)
  let i := (i, (inferExpr prog env .unknown i).2)
  let item := part (textItemMethod unit) [intIndex .int (indexedBy prog "_one_index" i, i.2)]
  let i := i.1
  let .call f vs := i | return item
  let some s := sliceOf f | return item
  let ts := vs.map fun v => (inferExpr prog env .unknown v).2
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
  let args := match (inferBase prog env q).ty with
    | some (.struct s) => slicesFor prog env s args
    | _ => args
  let (names, values) := (args.map splitKeyword).unzip
  let kept := Place.index q (indices args)
  match (inferBase prog env q).ty, values with
  | some t, values =>
    if !(libraryGetter t).isEmpty then match libraryIndex t args with
      | some (.ok e) => .index q (elementIndex prog env t e)
      | some (.error f) => .index q (.call f values)
      | none => kept
    else match t, values with
    | .struct s, values =>
      let cs := indexCallees prog s "__getitem__"
      -- A variant takes one type (#2059).
      let extra := if isVariantName s && values.length > 1 then some .extra else none
      match extra <|> misboundIndices cs names false, values with
      | some why, _ => .index q (.call (misboundCallee why) values)
      | none, [e] => if oneIndex cs false || cs.isEmpty then .index q e else kept
      | none, e :: _ => if cs.isEmpty then .index q e else kept
      | none, [] => kept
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
of the getter (`boundIndicesCall`). It stays as it is when the getter and the
setter do not take the same ones, or take none, when they are evaluated in another order than
that of the parameters, or when one of the two takes any number of them. -/
def memberBase (prog : Program) (env : TyEnv) (p : Place) : Place :=
  let bound? : Option Place := do
    let .index q i := p | none
    let args ← indices? i
    guard !args.isEmpty
    let some (.struct s) := (inferBase prog env q).ty | none
    let (names, values) := (args.map splitKeyword).unzip
    let (gets, sets) := (indexCallees prog s "__getitem__", indexCallees prog s "__setitem__")
    if (gets.length > 1 || sets.length > 1) && !gets.isEmpty then
      let .method _ g vs := bindMethod prog env q "__getitem__" args | none
      guard (g == "__getitem__" && args.length > 1 && vs == args)
      return .index q (.call boundIndicesCall values)
    let [getter] := gets | none
    let .call g vs := bindTo prog env [getter] names values (Thunk.mk fun _ => []) | none
    guard (g == "__getitem__")
    match sets with
    | [] => pure ()
    | [setter] =>
      let value := (setter.params.getLast?.map (·.2.name)).getD ""
      let .call h ws := bindTo prog env [setter] (names ++ [some value]) (values ++ [.int 0]) (Thunk.mk fun _ => []) | none
      guard (h == "__setitem__" && ws == vs ++ [.int 0])
    | _ => none
    pure (.index q (.call boundIndicesCall vs))
  bound?.getD p

/-- The call of `f`, which stands for the reason why the indices `values` do
not bind to the getter of the place `q`. -/
def misfitIndices (q : Place) (f : Name) (values : List Expr) : Expr :=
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
      if gets.isEmpty then .assign (.index q (values.headD e)) e else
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
        .expr (bindMethod prog env q "__setitem__" (args ++ [keywordArg value e]))
      | none, [], i :: _ =>
        -- With no setter, only a reference that the getter returns is assigned to.
        if gets.all (·.cand.fd.origin.isNone) then .assign (.index q i) e
        else .assign (memberBase prog env (bindIndices prog env q args)) e
      | none, _, _ => match names.any (·.isSome) || sets.any (·.params.getLast?.any (·.2.kind == .keyword)), (sets.map fun c => (c.params.getLast?.map (·.2.name)).getD "").eraseDups with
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
    | .call "$bound" vs => vs
    | i => (indices? i).getD [i]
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
      match misfit? (indexCallees prog s "__getitem__") (indexCallees prog s "__setitem__")
          names values e with
      | some call => .expr call
      | none =>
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
