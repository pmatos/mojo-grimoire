import MojoGrimoire.Parse.Keywords
import MojoGrimoire.Parse.TupleTypes

/-!
The constructors of a list that take their arguments by keyword (#1891):
`List[T](length=n, fill=v)`, `List[T](capacity=n)`, `List[T](copy=xs)` and
`List[T](move=xs^)`. A text of the library declares the first two
(`MojoGrimoire.Parse.listSource`), and the others are those of any type
(`MojoGrimoire.Parse.TyEnv.libraryCopy`).
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The new list of elements of the type `t`, when it is written, that a
call with the values `values`, given by the names `names`, makes. One that
gives no name copies the elements of its argument. The call that fits no
constructor has no matching one, once its arguments are typed, and neither
has `List()`, which gives no type. -/
def TyEnv.newList (prog : Program) (env : TyEnv) (t : Option Ty) (names : List (Option Name))
    (values : List Expr) (typed : Thunk (List TypedArg)) : Option Expr := do
  let t := t.map (env.collectionType prog false)
  let at_ (x : Name) := (names.idxOf? (some x)).bind (typed.get[·]?)
  let given := names.filterMap id
  let unfit : Expr :=
    let read := typed.get.map (borrowedTransfer ·.1)
    match t with
    | some t => .listInit t (read ++ [.bool false])
    | none => .call (noMatchName "$List") read
  if names.isEmpty && t.isNone then return unfit
  guard (!given.isEmpty && !given.contains uninitLength)
  if let ([some x], [e]) := (names, values) then
    if let some made := env.libraryCopy prog (t.map Ty.list) "List" x e then return made
  let call (g : Name) (t : Ty) (ps : List Param) : Expr :=
    let fits := (ps.all fun p => (at_ p.name).any fun r => (argumentFor prog env p.ty r).isSome)
    if !fits then unfit else
    let formals := ps.map fun p => (p, Formal.mk p.name .keyword none)
    match bindArgs (formals.map (·.2)) names with
    | .ok filled =>
      let (g, vs) := boundTo prog env (functionName g [Print.tyText t]) formals filled values
      .call (boundCallee g) vs
    | .error _ => unfit
  let copies (t : Ty) := copyingOf prog t != .none
  match given.length == names.length, given.mergeSort (· ≤ ·), t with
  | true, ["fill", "length"], _ =>
    let some t := t <|> (at_ "fill").bind fun r => materialized r.1 r.2 | some unfit
    some (if copies t then call "listFilled" t [⟨.read, "length", .int⟩, ⟨.read, "fill", t⟩] else unfit)
  | true, ["capacity"], some t => some (call "listReserved" t [⟨.read, "capacity", .int⟩])
  | _, _, _ => some unfit

/-- The array that `Array[E, n]()` makes, the call of `f` with no arguments: its
elements are what `E()` makes. When only the instances of generic code know
`n`, a function of the library stands for it (`madeArraySource`). An `E` that is
not `Defaultable` has no such array. The call stays as it is until the program declares the type `E`. -/
def defaultArray (prog : Program) (f : Name) : Option Expr := do
  guard (f.startsWith "Array[")
  let [.array t n] ← appliedArguments prog (tupleName [f]) | none
  guard ((Ty.structNames t).all fun s => (findStruct prog s).isSome)
  pure (if !conformsTo prog t "Defaultable" then .call (noMatchName f) []
    else if n ≥ unknownLength then .call (functionName "arrayMade" [Print.tyText (.array t n)]) []
    else .list (.array t n) (List.replicate n (construct t [])))

/-- The keywords of an array's constructors, other than `fill`. -/
def arrayKeywords : List Name :=
  ["uninitialized", "unsafe_assume_initialized", "__list_literal__"]

/-- The new array that a call of `f` with the arguments `args`, given by the
names `names`, makes: `Array[E, n](fill=v)`, where `v` is an `E` that can be
copied, or converts to one, or that of another array (`TyEnv.libraryCopy`). A
call that names only one of `arrayKeywords` stays as it is, and any other that
names a parameter has no matching constructor. -/
def filledArray (prog : Program) (env : TyEnv) (f : Name) (names : List (Option Name)) (args : List Expr)
    (typed : Thunk (List TypedArg)) : Option Expr := do
  guard ((f == "Array" || f.startsWith "Array[") && names.any (·.isSome))
  if let [x] := names.filterMap id then
    if arrayKeywords.contains x then return .call f args
    if let [e] := args then
      if let some made := env.libraryCopy prog none f x (splitKeyword e).2 then return made
  let filled : Option Expr := do
    let [some "fill"] := names | none
    let [r] := typed.get | none
    let [.array t n] ← appliedArguments prog (tupleName [f]) | none
    guard (copyingOf prog t != .none)
    let e ← argumentFor prog env t r
    pure (.call (functionName "arrayFilled" [Print.tyText (.array t n)]) [e])
  pure (filled.getD (.call (noMatchName f) (typed.get.map (borrowedTransfer ·.1))))

/-- The call of `f` with the arguments `args`, whose own calls are bound: a
constructor of a list of elements of the type `t`, when it is written
(`TyEnv.newList`), or what `other` makes of any other call. -/
def bindNewList (prog : Program) (env : TyEnv) (f : Name) (t : Option Ty) (args : List Expr)
    (other : List Expr → Expr) : Expr :=
  let list := f == "List" && (t.isSome ||
    (findStruct prog f).isNone && (findFun prog f).isNone && (env.lookup f).isNone)
  let (names, values) := (args.map splitKeyword).unzip
  let typed := Thunk.mk fun _ => values.map (inferExpr prog env .unknown)
  if let some e := (if args.isEmpty then defaultArray prog f else filledArray prog env f names args typed) then e else
  if list then (env.newList prog t names values typed).getD (other args) else other args

end MojoGrimoire.Parse
