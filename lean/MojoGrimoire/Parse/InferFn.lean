import MojoGrimoire.Parse.GenericValues
import MojoGrimoire.Parse.Functions
import MojoGrimoire.Check.FnTypes
import MojoGrimoire.Core.TypeValue
import MojoGrimoire.Core.Foreign

/-!
The inference of functions used as values (#418), for
`MojoGrimoire.Parse.InferExpr`.

The name of a function of the program that no variable in scope hides,
written with no call, is the function as a value, `funRef`, of its
function type (`funTy`). A call of a variable or a parameter of a
function type calls its value, as does a method call `p.m(…)` of a field
`m` of a function type when the receiver's struct has no method `m`. A
call of any other expression, such as `xs[0](…)` or `pick(b)(…)`, calls
its value too: a value of a function type is called with the parameters of
its type, which inference records in the call, and one of a struct that
declares `__call__` calls that method, with the value as its receiver
(`valueCall`). A C function has no declaration, and takes what each call
passes (`foreignType`).

A call of a name that a variable in scope hides follows no signature and
has no type: the checker rejects it, once it has typed the arguments
(#176), unless the variable has function type or its struct declares
`__call__`. So does a method call `p.m(…)` of a field `m`, when the
receiver's struct has no method `m`: a field whose struct declares
`__call__` calls it, on the place `p.m` (#196). `p.copy()` follows the same
rule. A field of function type calls its value, including a field named
`copy`.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- What the names of the copies of overloaded functions start with. No program can write them, for the space. -/
def overloadMark : Name := "overload "

/-- The function that gives as a value the one of the functions named `f` whose value has the type `t`, or a type
that converts to it, among the copies that `withOverloadedValues` makes. -/
def overloadMaker? (prog : Program) (f : Name) (t : Ty) : Option FunDecl :=
  let makers := prog.funs.filter fun fd =>
    fd.name.startsWith (valueMaker overloadMark) && fd.name.endsWith (" of " ++ f)
  let converts (u : Ty) := match t with
    | .struct s => (findStruct prog s).any fun sd => (sd.init.toList ++ sd.replacedInits).any fun fd =>
        (fd.params[1]?).any (·.ty == u)
    | _ => false
  (makers.find? (·.result == t)).orElse fun _ => makers.find? (converts ·.result)

/-- Whether the variable `x` is that of a loop over indices, or a copy of one (`TyEnv.elements`): its type is another
than theirs (#2505). -/
def TyEnv.holdsIndex (env : TyEnv) (x : Name) : Bool := env.elements.contains x && env.lookup x == some indexTy

/-- The value of the variable `x` of a loop over indices. -/
def heldIndex (x : Name) : Expr := .call heldIndexName [.place (.var x)]

/-- The value of the type `t` that inference made `e`, where the variable that `p` is takes it: that of a loop over
indices takes the value of another alone. -/
def TyEnv.storedHeld (env : TyEnv) (p : Place) (e : Expr) (t : Option Ty) : Expr :=
  match p with
  | .var x => if !env.holdsIndex x then e else if t == some heldIndexTy then .call heldValueName [e] else .call chainMisfit [e]
  | _ => e

/-- The name `x` read as an expression, where the variables of `env` are
in scope: a function of the program that no variable hides is the
function as a value, of its type (`funTy`), or of the struct that stands for it
when it takes any number of arguments (`valueMaker`), but for a function with a `ref`
parameter only where such a struct is expected, by its type `t` (#934), `None` is the value of its
type, and any other the variable, of its type in `env`. A name of the prelude
that stands for several functions is like one of the program that does, and one
with type arguments, `g[A, B]`, is an instance of `g` (`instanceValue?`). `Self`
is the name of the type of `self`. -/
def nameValue (prog : Program) (env : TyEnv) (x : Name) (t : Ty := .unknown) : Expr × Option Ty :=
  match env.lookup x with
  | some t => if env.holdsIndex x then (heldIndex x, some heldIndexTy) else (.place (.var x), some t)
  | none => if let some r := instanceValue? prog env x then r else if isAmbiguousName x then overloadValue x else
    match findFun prog x with
    | some fd =>
      let made := (findFun prog (valueMaker x)).filter fun _ =>
        fd.params.all (·.conv != .ref) || calledTy t || fixedOrigins prog fd
      if let some made := made then (.call made.name [], some made.result) else
      if overloadedFun prog x then overloadValue (ambiguousName x) else (.funRef x, some (functionTy prog fd))
    | none =>
      if x == "None" then (.call noneCall [], some .noneType)
      else if namesType prog x || isOriginName x && builtinName prog x then
        (.call (typeValueName x) [], some (.struct (typeValueName x)))
      else if namesGeneric prog x then
        (.call (typeValueName (openTypeName x)) [], some (.struct (typeValueName (openTypeName x))))
      else if namesPreludeTrait prog x || (VectorTy.ofName? x).isSome then
        (.call (typeValueName x) [], some (.struct (typeValueName x)))
      else if preludeOverloaded.contains x && builtinName prog x || importsSeveral prog x then (.funRef (ambiguousName x), none)
      else match x, env.lookup "self" with
        | "Self", some (.struct s) => (.call (typeValueName s) [], some (.struct (typeValueName s)))
        | _, _ => (.place (.var x), none)
where
  /-- The one of the functions that `f` marks whose type converts to the type expected, if just one does. -/
  overloadValue (f : Name) : Expr × Option Ty :=
    if let some made := overloadMaker? prog (markedBaseName f) t then (.call made.name [], some made.result) else
    match valuesOf prog (markedBaseName f) t with
    | [fd] => (.funRef fd.name, some (functionTy prog fd))
    | _ => (.funRef f, none)

/-- The variables `env` after `x` is declared with the value `e`: a copy of an element that is a function is one
too (`TyEnv.elements`), and so is one that a tuple holds, and what `next` gives. -/
def TyEnv.sameElement (env : TyEnv) (x : Name) (e : Expr) : TyEnv :=
  let same := match e with
    | .place p | .transfer p => env.elements.contains (splitPlace p).1
    | .method _ m _ => m == "$next" || m == "__next__"
    | _ => false
  if same && (env.lookup x).any standsApart then { env with elements := x :: env.elements } else env

/-- A type that the program writes in full where a value stands, `List[Int]`, as
the call `f` of `args` that the parser makes of it: the value that the name of a
type is. One whose arguments are wrong is the error of its first wrong part, as in
the type of a literal. -/
def writtenTypeValue (prog : Program) (f : Name) (args : List Expr) : Expr × Option Ty :=
  match args with
  | [.list t []] => match typeNameError prog t with
    | none =>
      let x := typeValueName (Print.tyText t)
      (.call x [], some (.struct x))
    | some (.unknownVariable x) => (.place (.var x), none)
    | some (.typeMismatch ..) => (.call chainMisfit [], none)
    | some _ => (.list t [], none)
  | _ => (.call f args, none)

/-- The name `x` passed to the parameter `prm`, a `mut` or a `ref` one: its place, or
what it is converted to (`inferPassed`). The name that a loop gives to a view only
reads it, so a `mut` parameter is given a new view, which may not change (#1225). -/
def passedName (prog : Program) (env : TyEnv) (prm : Param) (x : Name) : Expr :=
  if prm.conv == .mutable && env.loopViews.contains x then
    if prm.ty matches .listIter (.struct "$text") _ then readingView (.place (.var x)) else .method (.var x) wholeSlice []
  else (env.inferPassed prog prm (.place (.var x)) fun _ => nameValue prog env x).1

/-- The type of the callee `c` of a call that inference has read, when it is a
C function called for a result of the type that `t` gives: what the arguments
`args` pass are its parameters (#1907). -/
def foreignType (t : Ty) (c : Expr) (args : List (Expr × Option Ty)) : Option Ty :=
  match foreignCallee? c, t with
  | some _, .fn _ r _ => some (.fn (.ofList (args.map fun (_, u) => (none, .read, u.getD .unknown))) r .abiC)
  | _, _ => none

/-- The call of the value `c`, of type `t`, with the arguments that
`infer` infers for the parameters it is given: a value of a function type
is called with the parameters of its type, and gives its result; a struct
that declares `__call__` calls it, with `c` as its receiver; `max[T]` is a
function of the prelude (`explicitFunction`); the call of
any other value has no type, and the checker rejects it. -/
def valueCall (prog : Program) (infer : List Param → List Expr) (c : Expr) (t : Option Ty) :
    Expr × Option Ty :=
  match t with
  | some t@(.fn ps r _) => (.callValue t c (infer (fnParamList ps)), some r)
  | _ => match declaredMethod prog t "__call__" with
    | some (s, fd) => (.call (methodCallee s "__call__") (c :: infer fd.params.tail), some fd.result)
    | none => (explicitFunction prog c infer).getD (.callValue (t.getD .unknown) c (infer []), none)

/-- The call of the value `c`, of type `t`, as `valueCall` makes it, when
`t` is a function type or a struct that declares `__call__`, and else
none. -/
def callableCall? (prog : Program) (infer : List Param → List Expr) (c : Expr) (t : Option Ty) :
    Option (Expr × Option Ty) :=
  if t.any (· matches .fn ..) || (declaredMethod prog t "__call__").isSome then
    some (valueCall prog infer c t)
  else none

end MojoGrimoire.Parse
