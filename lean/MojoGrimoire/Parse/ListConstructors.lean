import MojoGrimoire.Parse.Keywords
import MojoGrimoire.Parse.TupleTypes
import MojoGrimoire.Parse.TupleValues

/-!
The constructors of a list that take their arguments by keyword (#1891):
`List[T](length=n, fill=v)`, `List[T](capacity=n)`, `List[T](unsafe_uninit_length=n)`,
`List[T](copy=xs)` and `List[T](move=xs^)`. A text of the library declares the first three
(`MojoGrimoire.Parse.listSource`), and the others are those of any type
(`MojoGrimoire.Parse.TyEnv.libraryCopy`).
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The new list that `List[T](x)`, or `List(x)` when `t` is none, makes of the
literal `x` of the elements `es`, which `typed` infers: they convert to the type
that the first has of its own, which must be the `T`
(`tests/sweep/literal-types/README.md`). One whose elements have that type
already is as any other. -/
def listOfLiteral (t : Option Ty) (es : List Expr) (typed : List TypedArg) (unfit : Expr) : Option Expr := do
  let own := typed.map fun r => materialized r.1 r.2
  let first ← own.head?.join
  guard (own.any (· != some first))
  match t with
  | none => do guard (first matches .list _); pure (.listInit first [.list (.list first) es])
  | some t =>
    if first == t then some (.listInit t [.list (.list t) es])
    else do guard (first.isNum && t.isNum); pure unfit

/-- What the braces `e` hold that are no value, those included for which a struct is already chosen. Where no type
is expected (`open_`), those with no names are a set or a dictionary, and so a value. -/
def heldInFill? (open_ : Bool) : Expr → Option (List Expr)
  | .call f args =>
    if f == bracedCall then (match args with
      | [.call _ es] => some es
      | _ => none)
    else if f == askedBraces then some args.dropLast
    else if f == namedBraces || !open_ && (f == setCall || f == dictCall) then some args else none
  | _ => none

/-- What a call that fits no constructor reads of its arguments, the values `values` given by the names
`names`, which `typed` infers: of braces given to `fill`, what they hold (`heldInFill?`, #2507). -/
def unfitParts (prog : Program) (env : TyEnv) (open_ : Bool) (names : List (Option Name)) (values : List Expr)
    (typed : List TypedArg) : List Expr :=
  (names.zip (values.zip typed)).flatMap fun (x, e, r) =>
    match (heldInFill? open_ e).filter fun _ => x == some "fill" with
    | some es => es.map fun a => (inferExpr prog env .unknown (splitKeyword a).2).1
    | none => [borrowedTransfer r.1]

/-- Whether inference found no initializer of the struct that takes what the braces hold of which it made `r`. -/
def unfitBraces (r : TypedArg) : Bool :=
  match r.1 with
  | .call f _ => (caseFault? f).any (· matches .unfit _)
  | _ => false

/-- The new list of elements of the type `t`, when it is written, that a
call with the values `values`, given by the names `names`, makes. One that
gives no name copies the elements of its argument. The call that fits no
constructor has no matching one, once its arguments are typed, and neither
has `List()`, which gives no type. -/
def TyEnv.newList (prog : Program) (env : TyEnv) (t : Option Ty) (names : List (Option Name))
    (values : List Expr) (typed : Thunk (List TypedArg)) : Option Expr := do
  let t := t.map (env.collectionType prog false)
  -- An element that is a view of a text has a type that names the origin.
  let at_ (x : Name) := ((names.idxOf? (some x)).bind (typed.get[·]?)).map fun r =>
    if r.2.any isTextSpan then env.heldElement prog r else r
  let given := names.filterMap id
  let unfit : Expr :=
    let read := unfitParts prog env t.isNone names values typed.get
    match t with
    | some t => .listInit t (read ++ [.bool false])
    | none => .call (noMatchName "$List") read
  if names.isEmpty && t.isNone then return unfit
  if let ([none], [.list .unknown es]) := (names, values) then
    let typed := es.map (inferExpr prog env .unknown)
    -- An element that does not convert is found before anything that is wrong in another.
    -- A literal of a list may convert when its own elements do.
    let misfit (t : Ty) (r : TypedArg) :=
      !(r.1 matches .list ..) && (materialized r.1 r.2).any (· != t) && (argumentFor prog env t r).isNone
    if !t.any fun t => typed.any (misfit t) then
      if let some made := listOfLiteral t es typed unfit then return made
  guard !given.isEmpty
  if let ([some x], [e]) := (names, values) then
    if let some made := env.libraryCopy prog (t.map Ty.list) "List" x e then return made
  let call (g : Name) (t : Ty) (ps : List Param) : Expr :=
    -- An empty list gives the origins that no other argument has (`originDecl?`).
    let like := g == "listReserved" && !(originsIn t).isEmpty
    let fits := (ps.all fun p => (at_ p.name).any fun r => (argumentFor prog env p.ty r).isSome)
    if !fits then unfit else
    let formals := ps.map fun p => (p, Formal.mk p.name .keyword none)
    match bindArgs (formals.map (·.2)) names with
    | .ok filled =>
      let (g, vs) := boundTo prog env (functionName g ((closedTypes [t]).map Print.tyText)) (formals.zip filled) values
      .call (boundCallee g) (if like then .list (.list t) [] :: vs else vs)
    | .error _ => unfit
  let copies (t : Ty) := copyingOf prog t != .none
  match given.length == names.length, given.mergeSort (· ≤ ·), t with
  | true, ["fill", "length"], _ =>
    let some t := t <|> (at_ "fill").bind fun r => materialized r.1 r.2 | some unfit
    some (if copies t && !(at_ "fill").any unfitBraces then call "listFilled" t [⟨.read, "length", .int⟩, ⟨.read, "fill", t⟩] else unfit)
  | true, ["capacity"], some t => some (call "listReserved" t [⟨.read, "capacity", .int⟩])
  | true, [n], some t => if n == uninitLength then some (call "listUnset" t [⟨.read, n, .int⟩]) else
    some (if n == "iterable" then .listInit t values else unfit)
  | true, ["iterable"], none => some (.call "List" values)
  | _, _, _ => some unfit

/-- The array that `Array[E, n]()` makes, the call of `f` with no arguments: its
elements are what `E()` makes. When only the instances of generic code know
`n`, a function of the library stands for it (`madeArraySource`). An `E` that is
not `Defaultable` has no such array. The call stays as it is until the program declares the type `E`. -/
def defaultArray (prog : Program) (f : Name) : Option Expr := do
  guard (f.startsWith "Array[")
  let [.array t n] ← appliedArguments prog (tupleName [f]) | none
  guard ((Ty.structNames t).all fun s => (findStruct prog s).isSome)
  if n ≥ negativeLength then return otherType .int
  pure (if !conformsTo prog t "Defaultable" then .call (noMatchName f) []
    else .call (functionName (if n ≥ unknownLength then "arrayMade" else "arrayDefault") [Print.tyText (.array t n)]) [])

/-- The keywords of an array's constructors, other than `fill`. -/
def arrayKeywords : List Name :=
  ["uninitialized", "unsafe_assume_initialized", "__list_literal__"]

/-- Whether `T()` makes a value of the type `t`: an array whose elements have a
default value, and a struct with an initializer of no arguments. -/
def hasDefault (prog : Program) : Ty → Bool
  | .array t n => n == 0 || (defaultElement prog t).isSome || hasDefault prog t
  | .struct s => isOptionalName s || (findStruct prog s).any fun sd =>
      (sd.init.toList ++ sd.methods.filter (initName ·.name)).any fun fd => fd.params.length == 1 && !sd.archetype
  | _ => false

/-- The new array that a call of `f` with the arguments `args`, given by the
names `names`, makes: `Array[E, n](fill=v)`, where `v` is an `E` that can be
copied, or converts to one, that of another array (`TyEnv.libraryCopy`),
`Array[E, n]()`, where `E` has a default value, and `Array[E, n](fill_with=f)`,
where `f` gives an `E` for each index. A call that names only one of
`arrayKeywords` stays as it is, and any other has no matching constructor. -/
def filledArray (prog : Program) (env : TyEnv) (f : Name) (names : List (Option Name)) (args : List Expr)
    (typed : Thunk (List TypedArg)) : Option Expr := do
  guard (f.startsWith "Array[" || f == "Array" && (names.any (·.isSome) || builtinName prog f && (env.lookup f).isNone))
  if let [x] := names.filterMap id then
    if arrayKeywords.contains x then return .call f args
    if let [e] := args then
      if let some made := env.libraryCopy prog none f x (splitKeyword e).2 then return made
  let filled : Option Expr := do
    let [.array t n] ← appliedArguments prog (tupleName [f]) | none
    let made (g : Name) (es : List Expr) := Expr.call (functionName g [Print.tyText (.array t n)]) es
    match names, typed.get with
    | [], _ => if (defaultElement prog t).isSome || hasDefault prog t then some (made "arrayDefault" []) else none
    | [some "fill"], [r] =>
      guard (copyingOf prog t != .none && !unfitBraces r)
      let written := (args.head?.map (splitKeyword · |>.2)).filter takesExpected
      let fitting ← argumentFor prog env t r
      pure (made "arrayFilled" [written.getD fitting])
    | [some "fill_with"], [(e, some (.fn ps u .plain))] =>
      guard (ps.types == [.int] && u == t)
      pure (made "arrayBuilt" [e])
    | _, _ => none
  let filled := if ((appliedArguments prog (tupleName [f])).any fun | [.array _ n] => n ≥ negativeLength | _ => false) then
    filled.map fun _ => otherType .int else filled
  pure (filled.getD (.call (noMatchName f) (unfitParts prog env (f == "Array") names (args.map (splitKeyword · |>.2)) typed.get)))

/-- The type of the elements of the list, whose type is `t` when it is written, or of the array that a call
of `f` makes: that of the value of `fill`, which braces take (#2507). -/
def filledElement (prog : Program) (env : TyEnv) (f : Name) (t : Option Ty) : Option Ty :=
  match t, appliedArguments prog (tupleName [f]) with
  | some t, _ => some (env.collectionType prog false t)
  | none, some [.array t _] => some t
  | _, _ => none

/-- The call of `f` with the arguments `args`, whose own calls are bound: a
constructor of a list of elements of the type `t`, when it is written
(`TyEnv.newList`), or what `other` makes of any other call. No constructor
makes a list from numbers, truth values or texts, not even from the characters
of a text, nor from several values that have no names. -/
def bindNewList (prog : Program) (env : TyEnv) (f : Name) (t : Option Ty) (args : List Expr)
    (other : List Expr → Expr) : Expr :=
  let list := f == "List" && (t.isSome ||
    (findStruct prog f).isNone && (findFun prog f).isNone && (env.lookup f).isNone)
  let (names, values) := (args.map splitKeyword).unzip
  let expected (x : Option Name) (e : Expr) : Ty :=
    let braces := (heldInFill? false e).isSome
    if x == some "fill" && (takesExpected e || braces) then (filledElement prog env f t).getD .unknown
    else if braces && ["length", "capacity", uninitLength].any (some · == x) then .int else .unknown
  let typed := Thunk.mk fun _ => (names.zip values).map fun (x, e) => inferExpr prog env (expected x e) e
  if let some e := (if args.isEmpty then defaultArray prog f else filledArray prog env f names args typed) then e else
  let scalar (r : TypedArg) : Bool := (materialized r.1 r.2).any fun u =>
    isTextSpan u || u matches .num _ | .bool | .string
  if !list then other args else
  let several := match t, names, typed.get with
    | none, [none], [r] => if unsettled r.1 then some (unsettledElement r).1 else none
    | _, _, _ => none
  if let some e := several then e else
  (env.newList prog t names values typed).getD <|
    if t.isNone && !values.isEmpty && names.all (·.isNone) &&
        (typed.get.all scalar || values.length > 1 && typed.get.all (·.2.isSome)) then
      .call (noMatchName f) (typed.get.map (borrowedTransfer ·.1))
    else other args

end MojoGrimoire.Parse
