import MojoGrimoire.Parse.OriginFunctions
import MojoGrimoire.Comptime.Reflection

/-!
What a declaration with parameters is with arguments in brackets: what it
stands for when every parameter has a value, and otherwise the same
declaration with fewer parameters open, `P[3, _]`
(`tests/sweep/open-types/README.md`).
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- Tries each of the readings `xs` in order, and gives the first that is not
rejected, or the error of the last. -/
def firstOf {α β : Type} (other : M β) (f : α → M β) : List α → M β
  | [] => other
  | [a] => f a
  | a :: as => do
    let st ← get
    match (f a).run st with
    | .ok (b, st) => set st; pure b
    | .error (.rejected _) => firstOf other f as
    | .error e => throw e

/-- The functions of the program named `g`, each with its index and its
signature in brackets. -/
def candidates (g : Name) : M (List (Nat × FunDecl × CtSig)) := do
  let p := (← get).source
  let all := p.funs.zipIdx.filter fun (fd, _) => fd.name == g
  pure (all.zipIdx.map fun ((fd, i), k) => (i, fd, (signature? p (signatureKey none g k)).getD {}))

/-- The value that a use of the function `g` of the program is. A call may mean
one of its functions with parameters too, so where there is one, the name is of
several functions, which a type that is expected tells apart. -/
def functionValue (r : Reader) (g : Name) : M Meaning := do
  requestPlain r g
  let st ← get
  let prog := { st.out with markers := st.source.markers }
  if let some sd := (findFun prog g).bind (originStruct? prog) then
    unless prog.structs.any (·.name == sd.name) do
      modify fun st => { st with
        out := { st.out with
          structs := st.out.structs ++ [sd]
          order := if st.checking then st.out.order ++ [.struct st.out.structs.length sd.defaultMembers] else st.out.order } }
  let open_ := (← candidates g).any fun (_, _, sig) => sig != {}
  pure (.value (.place (.var (if open_ then ambiguousName g else g))) .unknown)

/-- The argument `e` of a call that takes a type from its arguments. The name of
several functions is there the one that takes no parameters, if just one does. -/
def onlyPlain (e : Expr) : M Expr := do
  let (keyword, .place (.var x)) := splitKeyword e | pure e
  if !isAmbiguousName x then return e
  match (← candidates (markedBaseName x)).filter fun (_, _, sig) => sig == {} with
  | [_] =>
    let e := Expr.place (.var (markedBaseName x))
    pure (keyword.elim e (keywordArg · e))
  | _ => pure e

/-- What the declaration `g` with the parameters `sig` is after the arguments
`args` in brackets, where `start` says what it had before: `whole` of the
values of all parameters, or an open type. One that the brackets do not mention
has its default value; one before `//` stays to be inferred. -/
def boundTo (r : Reader) (sc : Scope) (g : Name) (sig : CtSig) (start : Start) (args : List BracketArg)
    (whole : List (Name × Meaning) → M Meaning) : M Meaning := do
  let left := openFrom sig start
  if left.isEmpty then reject sc (.arityMismatch g 0 args.length)
  let bound ← givenValues r sc g sig (namesAround sig start) args start
  let open_ := (leftOpen left args).filter fun x => (bound.lookup x).isNone
  let rest := left.filter fun p => (bound.lookup p.name).isNone && !open_.contains p.name && p.kind != .variadic
  if open_.isEmpty && rest.all (·.default.isSome) then return ← whole (← bindParams r sc g sig [] args (start := start))
  if rest.any (·.default.isNone) then reject sc (.arityMismatch g left.length args.length)
  return .family g (bound ++ namesAround sig start) (rest.map (·.name) ++ start.2)

/-- Rejects a function or a method with the parameters `sig` that has the arguments `args` in brackets and no
call, when these leave out `*Ts` while a parameter before it has a default value: Mojo gives `*Ts` a value of
its own then, which has no type. -/
def rejectLeftPack (sc : Scope) (sig : CtSig) (args : List BracketArg) : M Unit := do
  let before := sig.params.takeWhile (·.kind != .variadic)
  if before.length < sig.params.length && before.any (·.default.isSome) &&
      (args.filter (·.1.isNone)).length ≤ before.length then
    reject sc (.typeMismatch .unknown .unknown)

/-- What the constant `c` is with the values `params` of its parameters, where
`start` has the names around it. -/
def constantWith (r : Reader) (sc : Scope) (c : CtConst) (start : Start) (params : List (Name × Meaning)) :
    M Meaning := do
  let some e := c.value | outside "a constant with no value"
  let names := params ++ namesAround c.sig start
  let g := constantKey c
  forceOf r sc g (.later (← instanceKey g names) c.ty e names (declScope g) id)

/-- The generic type `g` of the library whose parameters have the values
`params`. -/
def libraryWith (g : Name) (params : List (Name × Meaning)) : M Ty := do
  let count (e : Expr) (what : String) : M Nat := do
    match (plainNorm e).int? with
    | some k => pure (lengthOf k)
    | none => sizeOf e what
  let values : List Meaning := params.map (·.2)
  readAll values
  match g, values with
  | "Array", [.type t, .value n _] => pure (.array t (← count n "the size of an array"))
  | "Scalar", [.value d _] => pure (.num (← laneOf d))
  | "SIMD", [.value d _, .value n _] => pure (VectorTy.ty ⟨← laneOf d, ← count n "a number of lanes"⟩)
  | _, ms => do
    let ts ← ms.mapM fun
      | .type t => pure [t]
      | .value n _ => return [literalTy (← count n "the size of a type")]
      | _ => pure []
    pure (libraryTy g ts.flatten)

/-- What `reflect` is with the arguments `args` in brackets: the handle of a
type. `List` with no brackets is no type. -/
def reflected (r : Reader) (sc : Scope) (args : List BracketArg) : M Meaning := do
  let [(_, e)] := args | reject sc (.arityMismatch reflectWord 1 args.length)
  if let .place (.var x) := e then
    if x != "List" && (nameParts x).isNone && (← r.known sc (.var x)).isNone && (← typeOrTraits? r sc e).isNone then
      reject sc (if (libraryParams? (← get).source x).isSome then .typeMismatch (.struct "AnyType") .unknown else .unknownVariable x)
  let given := (argumentFor r sc sc { name := "T", bounds := ["AnyType"] } e).run (← get)
  match ← (match given with
    | .error (.rejected ⟨_, .invalidType t⟩) => reject sc (.typeMismatch (.struct "AnyType") t)
    | .error e => throw e
    | .ok (m, st) => do set st; pure m) with
  | .type t => return .handle t
  | _ => reject sc (.typeMismatch (.struct "AnyType") .unknown)

/-- What the member `c` with parameters, named `k`, that a trait of the type
parameter with the archetype `a` asks for is with the arguments `args` in
brackets: a type of which the bounds are known, or an unknown value. -/
def askedMember (r : Reader) (sc : Scope) (a k : Name) (c : CtConst) (args : List BracketArg) : M Meaning := do
  let self := [("Self", Meaning.type (.struct a))]
  let g := a ++ "." ++ k
  let params ← bindParams r sc g c.sig self args
  let key ← instanceKey g params
  if let some ks := memberBounds (← get).source c then
    if let some x := (← get).instances.lookup key then return .type (.struct x)
    let sd ← declareBounded a s!"{k}{(← get).instances.length}" ks
    modify fun st => { st with instances := (key, sd.name) :: st.instances }
    return .type (.struct sd.name)
  let t ← r.ty { sc with names := params ++ self } c.ty
  return .value (← symbolFor (unknownNorm t key) t) t

/-- What the function `m`, which was declared with the type `h`, is with the arguments `args` in brackets. They are for
the parameters of the type. When these all have a value, it is a function of the type that is left. -/
def appliedAs (r : Reader) (sc : Scope) (m : Meaning) (h : HeldAs) (args : List BracketArg) : M Meaning := do
  let st ← get
  let some (sig, _, t, around) := st.openTypes.lookup h.type | outside s!"the function type `{h.type}`"
  let scope (names : List (Name × Meaning)) : Scope := { names := names ++ around, within := declScope h.type, static := true }
  match ← boundTo r sc h.type sig (h.given, h.closed) args fun params => pure (.family "" params []) with
  | .family "" params _ =>
    let .family g given closed := settledHeld st m { h with given := params } | return m
    let [(i, _, own)] ← candidates g | return m
    let f ← requestFun r i (← bindParams r sc g own [] [] (start := (given, closed)))
    return .value (.place (.var f)) (← r.ty (scope params) t)
  | .family _ given closed =>
    -- A parameter that is not mentioned has its default value from here on.
    let mut given := given
    let mut left : List Name := []
    for p in sig.params.filter (closed.contains ·.name) do
      let some e := p.default | continue
      if sig.params.any fun q => (given.lookup q.name).isNone && Expr.names q.name e then left := left ++ [p.name] else
      given := given ++ [(p.name, ← argumentFor r (scope given) (scope given) p e)]
    return heldAs { h with given, closed := left } m
  | m => return m

/-- What the declaration `m` is with the arguments `args` in brackets. -/
def applied (r : Reader) (sc : Scope) (m : Meaning) (args : List BracketArg) : M Meaning := do
  match m, args with
  | .question t k, [(none, e)] | .question t k, [(some "name", e)] =>
    if k == "FieldAt" then return .handle (← fieldTypeAt r sc t e)
    if k == "Field" || k == "field" then return .handle (← fieldTypeNamed sc t (← constantText r sc e))
  | .fieldTypes t, [(none, e)] => return .type (← fieldTypeAt r sc t e)
  | .types _ ts texts, [(none, i)] => return ← typeAt r sc ts texts i
  | _, _ => pure ()
  let st ← get
  let subscripted := match m with
    | .type (.struct a) => isArchetype st.out a
    | .traits _ => true
    | _ => false
  if subscripted then reject sc (.notAList .unknown)
  let .family g given closed := m
    -- Brackets after a value that is no function are no type.
    | reject sc (match m with
      | .value (.place _) _ => noBrackets "" false args
      | .type _ => .arityMismatch "" 0 args.length
      | _ => .valueAsType "")
  if let (m, some h) := heldType? m then return ← appliedAs r sc m h args
  if g == reflectWord then return ← reflected r sc args
  if g == reflectFunctionWord then return ← reflectedFunction r sc args
  if let some (a, k, c) ← askedFamily? g then return ← askedMember r sc a k c args
  let start : Start := (given, closed)
  let p := (← get).source
  if p.structs.any (·.name == g) then
    return ← boundTo r sc g (parametersOf p g) start args fun params => do
      pure (.type (.struct (← reachStruct r sc g params)))
  if let some ps := libraryParams? p g then
    return ← boundTo r sc g { params := ps } start args fun params => .type <$> libraryWith g params
  match constantAt? p g with
  | some c => boundTo r sc g c.sig start args (constantWith r sc c start)
  | none =>
    let one (c : Nat × FunDecl × CtSig) : M Meaning := do
      rejectLeftPack sc c.2.2 args
      boundTo r sc g c.2.2 start args fun params => do pure (.value (.place (.var (← requestFun r c.1 params))) .unknown)
    let all ← candidates g
    -- Brackets that fit none of several functions leave the name of all of them.
    let others := if all.length > 1 then [none] else []
    let several := pure (.value (.place (.var (ambiguousName g))) .unknown)
    firstOf (reject sc (.unknownVariable g)) (fun c => c.elim several one) (all.map some ++ others)

/-- The mark of the error of the constant `s`, whose value is `e`, where a type
stands. A function whose own signature names the constant cannot have its type
before the constant has its value. -/
def valueInType (sc : Scope) (s : Name) (e : Expr) : M Name := do
  let f := match e with
    | .place (.var x) => x
    | _ => ""
  let needs (fd : FunDecl) := fd.name == f && (fd.result :: fd.params.map (·.ty)).any fun t => (Ty.structNames t).contains s
  markedUse sc e (if (← get).source.funs.any needs then .recursiveStruct s else .valueAsType s)

/-- The type `t` whose name `s` is that of no declaration known at compile time: `Never`, `NoneType`,
or a type of the program or the library. One that needs parameters is an open type, and
the subscript of a constant, `K[0]`, is a value. -/
def unnamedType (r : Reader) (sc : Scope) (t : Ty) (s : Name) : M Ty := do
  let source := (← get).source
  if (libraryParams? source s).isSome then reject sc (.invalidType t)
  if let some (h, _) := nameParts s then
    if (← r.known sc (.var h)).any (·.subscripts) then reject sc (.valueAsType s)
  if (findStruct source s).isSome then return t
  pure (match s with
    | "Never" => neverType
    | "NoneType" => noneTy
    | _ => t)

/-- Rejects the value `v`, of which no type is known, when it is the name of a function of `source`: where the
type `t` is expected, a number, a truth value or a text, and where none is expected, one that is declared
several times. -/
def rejectFunction (source : Program) (sc : Scope) (t : Ty) (v : Expr) : M Unit := do
  let .place (.var g) := v | return
  let f := if isAmbiguousName g then markedBaseName g else g
  let count := source.funs.countP (·.name == f)
  if isBasic t && count > 0 then reject sc (.typeMismatch t .unknown)
  if t == .unknown && count > 1 then reject sc (.ambiguousCall f)

/-- Rejects the member `k` of the value `e` when that is a function that brackets
made from one of the program. One that is written so has its error where it is used. -/
def noMember (sc : Scope) (e : Expr) (k : Name) : M Unit := do
  let .place (.var f) := e | pure ()
  let st ← get
  if (findFun st.out f).isSome && (findFun st.source f).isNone then reject sc (.unknownAttribute (baseName f) k)

/-- What the member `k` of the declaration `m` is, some of whose parameters are
open: a parameter that has a value, or a constant that needs none that is
open. -/
def openMember (r : Reader) (sc : Scope) (m : Meaning) (k : Name) : M (Option Meaning) := do
  let .family g given closed := m | pure none
  let p := (← get).source
  let sig := parametersOf p g
  if let some q := sig.params.find? (·.name == k) then
    if let some m := given.lookup k then return some m
    let some e := q.default.filter fun _ => closed.contains k | reject sc (.arityMismatch g sig.params.length given.length)
    let own : Scope := { sc with names := given ++ [("Self", m)], static := true }
    if (openFrom sig (given, closed)).any fun q => Expr.names q.name e then reject sc (.arityMismatch g sig.params.length given.length)
    return some (← seeing g (argumentFor r own own q e))
  if !p.structs.any (·.name == g) then return none
  match ← constantOf (some g) (meaningText (← get).table m ++ ".") [("Self", m)] k with
  | some m => some <$> force r sc m
  | none => pure none

/-- Whether the type named `s` applies a generic type of the library to
numbers and to types that the program that is made has. -/
def appliesKnown (st : State) (s : Name) : Bool :=
  (genericIn? (.struct s)).any fun g =>
    let ts := writtenArguments g (.struct s)
    !ts.isEmpty && ts.all fun t => (typeNumber? t).isSome || (Ty.structNames t).all fun x => (findStruct st.out x).isSome

end MojoGrimoire.Comptime
