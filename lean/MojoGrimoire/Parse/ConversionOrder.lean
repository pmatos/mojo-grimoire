import MojoGrimoire.Parse.LateFields

/-!
When the conversions of a call's arguments run (#1753).

A call evaluates every argument before it converts any, and then runs the
conversions that `@implicit` initializers make in the order of its
parameters. So in `f(e(1), e(2))`, where both arguments are converted, both
calls of `e` run first. An element of a literal whose type is expected, and
which is no argument, is converted as soon as it is evaluated instead.

A copy into a `var` parameter takes its turn among the conversions, and so do a
value that becomes an optional one, a list literal and a tuple of places. In
`f(a, 1)`, where both parameters are converted or copied, `a` is copied before
`1` is converted.

A constant of compile-time code and a default value (`madeConstant`) are made
after all of these, in the order of the parameters (#1689).

In `q[i] = v`, which calls the setter of a struct, the value `v` first takes
the type that the getter gives. Only then are the index and the value
converted, as the arguments of the setter.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- Whether the struct `sd` declares a conversion. That of the library's `NoneType` does nothing. -/
def convertsImplicitly (sd : StructDecl) : Bool := !sd.implicitInits.isEmpty && sd.name != noneTypeName

/-- Whether the program declares a conversion. -/
def hasConversions (prog : Program) : Bool := prog.structs.any convertsImplicitly

/-- Whether inference made the argument `arg` from `raw` by converting it
(`converted?`). -/
def TyEnv.convertsArg (prog : Program) (env : TyEnv) (raw arg : Expr) : Bool :=
  match arg with
  | .call n (_ :: _) => (findStruct prog n).any fun sd => !sd.implicitInits.isEmpty &&
      (inferExpr prog env .unknown raw).2 != some (.struct sd.name)
  | _ => false

/-- What braces hold that stand for a value of a struct where the type `t` is expected, which is made late, as a
conversion is (#1740). -/
def TyEnv.bracesHold? (prog : Program) (env : TyEnv) (t : Ty) : Expr → Option (List Expr)
  | .call f es =>
    if f == bracedCall then match es with
      | [.call _ es] => some es
      | _ => none
    else if f != setCall && f != openBracesCall then none else
      match t with
      | .struct s => if !isAppliedName s && (findStruct prog s).isSome && (inferExpr prog env t (.call f es)).1 matches .call _ _ then some es else none
      | _ => none
  | _ => none

/-- Whether one of the operands `es` may be braces that are made late (`bracesHold?`). -/
def holdsBraces (es : List Expr) : Bool :=
  es.any fun | .call f _ => f == bracedCall || f == setCall || f == openBracesCall | _ => false

/-- The order of the arguments `es` of a call, whose turns are `turns`, once
those that do something are evaluated: that of the parameters, but for the
constants, which are made last. It gives the turn of each. -/
def constantTurns (turns : List Nat) (es : List Expr) : List Nat :=
  let given := (if turns.isEmpty then List.range es.length else turns).zip (es.map madeConstant)
  let sorted (made : Bool) := ((given.filter (·.2 == made)).map (·.1)).mergeSort
  sorted false ++ sorted true

/-- Whether the program sees in which order the arguments of a call are copied,
moved, converted and destroyed. -/
def seesTurns (prog : Program) : Bool :=
  prog.structs.any fun sd => convertsImplicitly sd || sd.copyInit.isSome || sd.moveInit.isSome || sd.deinit.isSome

/-- What an operation does with an operand, once every operand is evaluated: it
is there already (`evaluated`), it is loaded in its turn, as a copy into a
`var` parameter or a list literal is (`loaded`), or it is made in its turn from
values that are there, as a conversion and a tuple of places are (`made`). -/
inductive OperandStep where
  | evaluated
  | loaded
  | made
deriving BEq

/-- Whether the operand `e` is a tuple of places that may change, literals of
lists and such tuples. It is made in its turn. A tuple with any other element,
such as a call, a transfer or a borrowed value that cannot change, is made as
soon as that is evaluated. -/
def TyEnv.tupleOfPlaces (prog : Program) (env : TyEnv) : Expr → Bool
  | .call "$tuple" es => es.attach.all fun ⟨e, _⟩ => match e with
    | .place p => env.freePlace prog p
    | .list .. => true
    | e => env.tupleOfPlaces prog e
  | _ => false

/-- Whether inference made `arg`, of the type `t`, from `raw` by a conversion,
one to an optional value included, or whether it is a literal in braces, which is
converted to a dictionary or a set. -/
def TyEnv.madeArg (prog : Program) (env : TyEnv) (t : Option Ty) (raw arg : Expr) : Bool :=
  env.convertsArg prog raw arg || raw matches .call "$dict" _ | .call "$setOf" _ || (t.any fun t => (env.bracesHold? prog t raw).isSome) || (t.any fun t => (heldTy? prog t).isSome &&
    arg matches .call _ (_ :: _) && (inferExpr prog env .unknown raw).2 != some t)

/-- The type of the hidden variable that takes the argument `a` of a parameter of the type `t`: none for a
dictionary literal that becomes the text of an `Error`, which has a type of its own (#1770). -/
def turnTy (prog : Program) (t : Ty) (a : Expr) : Ty :=
  if a matches .call "$dict" _ && t == errorTy prog then .unknown else t

/-- The step of each of the elements of the list literal `raw`, which inference
made `arg`, of the type `t`. -/
def TyEnv.listSteps (prog : Program) (env : TyEnv) (t : Option Ty) : Expr → Expr → List OperandStep
  | .list _ es, .list _ args => (es.zip args).map fun (raw, arg) =>
    if env.tupleOfPlaces prog raw || env.madeArg prog (t.map elementTy) raw arg then .made else match raw with
    | .place _ | .list _ (_ :: _) => .loaded
    | _ => .evaluated
  | _, _ => []
where
  /-- The type of the elements of a list or an array of the type given. -/
  elementTy : Ty → Ty
    | .list u | .array u _ => u
    | _ => .unknown

/-- The arguments `es` of the call `e`, each with what inference makes of it and
the type of its parameter. -/
def TyEnv.inferredArgs (prog : Program) (env : TyEnv) (e : Expr) (es : List Expr) :
    List (Expr × Option Expr × Option Param) :=
  let args := match e, (inferExpr prog env .unknown e).1 with
    | .method .., .call _ as => as.drop (as.length - es.length)
    | _, .call _ as | _, .method _ _ as => as
    | _, _ => []
  let prms := env.operandParams prog e
  es.zipIdx.map fun (raw, i) => (raw, args[i]?, prms[i]?)

/-- The step of each of the arguments `es` of the call `e`. A list literal with
an element that is made in its turn is made as a whole in its own. -/
def TyEnv.argumentSteps (prog : Program) (env : TyEnv) (e : Expr) (es : List Expr) : List OperandStep :=
  (env.inferredArgs prog e es).map fun
    | (raw, some arg, prm) =>
      if env.tupleOfPlaces prog raw || env.madeArg prog (prm.map (·.ty)) raw arg then .made else match raw with
      | .place _ => if prm.any (·.conv == .owned) then .loaded else .evaluated
      | .list _ (_ :: _) =>
        if (env.listSteps prog (prm.map (·.ty)) raw arg).contains .made then .made else .loaded
      | _ => .evaluated
    | (_, none, _) => .evaluated

/-- The step of each of the elements `es` of a literal, which it loads in turn. -/
def TyEnv.elementSteps (prog : Program) (env : TyEnv) (es : List Expr) : List OperandStep :=
  es.map fun
    | .place _ | .list _ (_ :: _) => .loaded
    | e => if env.tupleOfPlaces prog e then .made else .evaluated

/-- Whether the operand `e` runs something before its operation. A constant of
compile-time code and a default value are made last. -/
def TyEnv.acts (prog : Program) (env : TyEnv) : Expr → Bool
  | .call "$tuple" es => !env.tupleOfPlaces prog (.call "$tuple" es) || es.attach.any fun ⟨e, _⟩ => env.acts prog e
  | .list _ es | .call "$setOf" es | .call "$openBraces" es => es.attach.any fun ⟨e, _⟩ => env.acts prog e
  | .call "$braced" [.call _ es] => es.attach.any fun ⟨e, _⟩ => env.acts prog e
  | e => !madeConstant e && !env.inert prog false e

/-- Whether an operand among `es` is made in its turn, but stands before
something that is evaluated first: `steps` are the steps of the operands. -/
def TyEnv.madeEarly (prog : Program) (env : TyEnv) (es : List Expr) (steps : List OperandStep) : Bool :=
  steps.zipIdx.any fun (s, i) => s == .made && (es.drop (i + 1)).any (env.acts prog)

/-- Whether one of the operands `es`, which take the steps `steps`, comes before
the turn of a later one: it is loaded, or it is a list literal, which then dies
after what is made later. -/
def comesFirst (es : List Expr) (steps : List OperandStep) : Bool :=
  steps.contains .loaded || es.any (· matches .list _ (_ :: _))

/-- Whether an operand among `es` is made in a turn that comes after something
that waits for it (`madeEarly`), or before something that it waits for
(`comesFirst`). -/
def TyEnv.takesTurns (prog : Program) (env : TyEnv) (es : List Expr) (steps : List OperandStep) : Bool :=
  env.madeEarly prog es steps || steps.zipIdx.any fun (s, i) =>
    s == .made && comesFirst (es.take i) (steps.take i)

/-- Whether the elements `es` of a literal take turns that it does not give them
by itself (`takesTurns`): `known` says whether the type of each is expected. A
list literal whose type is expected is made at once, before anything else is
loaded. -/
def TyEnv.elementsTurn (prog : Program) (env : TyEnv) (es : List Expr) (known : Bool) : Bool :=
  env.takesTurns prog es (env.elementSteps prog es) ||
    known && (es.dropWhile (· matches .list ..)).any (· matches .list _ (_ :: _))

/-- Whether an element of a list literal among the arguments `es` of the call
`e` is made in its turn, but stands before one that is evaluated first. -/
def TyEnv.elementsWait (prog : Program) (env : TyEnv) (e : Expr) (es : List Expr) : Bool :=
  es.any (· matches .list _ (_ :: _ :: _)) && (env.inferredArgs prog e es).any fun
    | (.list t xs, some arg, prm) => env.madeEarly prog xs (env.listSteps prog (prm.map (·.ty)) (.list t xs) arg)
    | _ => false

/-- The operands among `es` before the last one that is made in its turn, each
with whether it takes its own turn before that. -/
def turnsBefore (es : List Expr) (steps : List OperandStep) : List Bool :=
  let first := (steps.reverse.dropWhile (· != .made)).tail.reverse
  if comesFirst (es.take first.length) first then first.map (· != .evaluated) else []

/-- Whether the arguments of the call `e`, or of the call that an operator
makes, take turns that the call alone does not give them. One converted waits for an argument after it that does something,
and for a copy before it. One of a call whose arguments
stand in another order than the parameters (`calleeTurns`), or whose constants
do not stand last, waits for its turn. So does the getter of a field of a
subscript read late (`gettersWait`, `mixedTuple`), the receiver of a method
included. -/
def TyEnv.waits (prog : Program) (env : TyEnv) (e : Expr) : Bool :=
  let late (es : List Expr) (turned : Bool := false) : Bool :=
    let steps := env.argumentSteps prog e es
    turned && steps.contains .made || env.takesTurns prog es steps
  let getters := match e with
    | .call f es => f == tupleCall && env.mixedTuple prog es || f != condCall && (augOps.lookup f).isNone &&
        (env.gettersWait prog es || env.loadsWait prog e es)
    | .method p _ es => env.gettersWait prog (.place p :: es) || env.loadsWait prog e es
    | _ => false
  let operands := match e with
    | .call _ es | .method _ _ es => es
    | _ => []
  if getters then true else if !seesTurns prog && !holdsBraces operands then false else
  match e with
  | .call "$tuple" _ => false
  | .call f es => f != condCall && f != typedRefCall && (env.elementsWait prog (.call f es) es ||
      es.length ≥ 2 && late es ((boundName? f).any fun g =>
        let ts := (calleeTurns g).1
        !ts.isEmpty && ts != constantTurns ts es))
  | .method p m es => env.elementsWait prog (.method p m es) es || es.length ≥ 2 && late es
  | .binary _ a b => late [a, b]
  | _ => false

/-- Whether one of several indices `i` of the place `q` is converted only once
another is evaluated (`waits`). -/
def TyEnv.indicesWait (prog : Program) (env : TyEnv) (q : Place) : Expr → Bool
  | .call f es => isBoundIndices f && (!(indexTurns f).isEmpty || env.waits prog (.method q (getterOf (.call f es)) es))
  | _ => false

/-- Whether the call of `setter` for the index or indices `is` of a place, and what else it takes, `others`, converts one
of them. One that `getter` takes by `ref` is converted before, in its turn (#1582). -/
def TyEnv.convertsIndex (prog : Program) (env : TyEnv) (getter setter : FunDecl) (is others : List Expr) : Bool :=
  let prms := getter.params.tail
  (is.zip (inferArgs prog env setter.params.tail (is ++ others))).zipIdx.any fun ((i, i'), k) =>
    (prms[k]?).all (·.conv != .ref) && env.convertsArg prog i i'

/-- The type that `v` takes first in `q[i] = v`, that of the getter, when the
setter converts the index after it, or the value once more. -/
def TyEnv.storedAs (prog : Program) (env : TyEnv) (q : Place) (i v : Expr) : Option Ty :=
  if !hasConversions prog then none else
  let t := env.placeTy prog q
  match declaredMethod prog t (getterOf i), declaredMethod prog t (setterOf i) with
  | some (_, getter), some (_, setter) =>
    let is := indexValues i
    match setter.params.getLast? with
    | some prm =>
      if env.convertsIndex prog getter setter is [v] || (implicitInit? prog getter.result prm.ty).isSome then some getter.result else none
    | none => none
  | _, _ => none

end MojoGrimoire.Parse
