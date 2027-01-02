import MojoGrimoire.Parse.AllocationCalls
import MojoGrimoire.Parse.FunctionSource
import MojoGrimoire.Parse.FunctionDefaults
import MojoGrimoire.Parse.Representation
import MojoGrimoire.Parse.Hashing
import MojoGrimoire.Parse.IteratorValues
import MojoGrimoire.Parse.Binary
import MojoGrimoire.Parse.OptionalValues
import MojoGrimoire.Parse.TupleValues
import MojoGrimoire.Parse.VariantValues
import MojoGrimoire.Parse.VariableUses
import MojoGrimoire.Core.TypeValue

/-!
Which declaration a call of a function of the prelude runs (#1824).

The types of the arguments choose it, the first one first: a later argument
of the same parameter type is converted to it, as a literal is, or a value
that an `@implicit` initializer takes. A call that no declaration takes
fails as a call of an overloaded function does, or, for a function with one
declaration, by the argument that does not fit.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The type of the inferred value `r`, and of a view also whether it may change its
elements, which its representation tells (#1225): it may when the place that it is of
may, and it is known not to when it is a slice of a list or an array that may not. Nothing is
known of a view that a `Span[T, _]` parameter is given. -/
def TyEnv.shownTy (prog : Program) (env : TyEnv) (r : Expr × Option Ty) (t : Ty) : Ty :=
  match t with
  | .listIter u (.view .inferred) =>
    if u == .struct "$text" then t else if env.mutableAt prog r.1 then .listIter u (.view .changing) else
    match r.1 with
    | .method p m _ =>
      if (sliceOf m).isSome && (env.placeTy prog p) matches some (.list _) | some (.array ..) then .listIter u (.view .reading) else t
    | _ => t
  | t => t

/-- The argument `r` where a value of the type `t` is read, when it is one or
becomes one. A literal of a float beside an integer stays under the
conversion, which is an error of its own. -/
def argumentFor (prog : Program) (env : TyEnv) (t : Ty) (r : TypedArg) : Option Expr :=
  let read := fun e => some (borrowedTransfer e)
  if materialized r.1 r.2 == some t then read (given t r).1
  else if let some r := lengthAs? prog t r then read r.1
  else if let .num _ := t then
    if (literalNumber? r.1).isSome then read (given t r).1 else none
  else if let some r := (t.lanes?).bind (filled? · r) then read r.1
  else if let some r := converted? prog t r then read r.1
  else if let some r := (heldTy? prog t).bind (wrapped t · r) then read r.1
  else match untypedList r.1 with
    | some _ => (env.literalFit prog t r.1).bind fun fits => if fits then read (env.retype prog t r.1).1 else none
    | none => none

/-- The call of the function `g` of the prelude on the arguments `rs`, whose
parameters have the types `ts`, with its result `u`, when they fit. -/
def callFor (prog : Program) (env : TyEnv) (g : Name) (ts : List Ty) (rs : List TypedArg) (u : Ty) :
    Option (Expr × Option Ty) := do
  guard (ts.length == rs.length)
  let es ← (ts.zip rs).mapM fun (t, r) => argumentFor prog env t r
  pure (.call (functionName g (ts.map Print.tyText)) es, some u)

/-- Whether `min` and `max` take values of the type `t`: they are compared
and copied. -/
def comparedAndCopied (prog : Program) : Ty → Bool
  | .array t _ => comparedAndCopied prog t
  | t => conformsTo prog t "Comparable" && copyingOf prog t != .none

/-- Whether a loop can walk a value of the type `t` by reference, and test
each element for truth: a list, an array, a view, or a collection such as a dictionary,
whose keys are walked, or an optional. -/
def walksTruths (prog : Program) (t : Ty) : Bool :=
  (rangeType? t).isSome || match t with
  | .list u | .array u _ | .listIter u (.view _) => isBoolable prog u
  | t => (collectionElem? prog t).any (isBoolable prog)

/-- Whether `f` has the type of a function that says whether one value of the
type `u` goes before another: it reads both, and does not raise. -/
def ordersValues (u : Ty) : Ty → Bool
  | .fn (.cons _ .read a (.cons _ .read b .nil)) .bool .plain => a == u && b == u
  | _ => false

/-- The call of the function `f` on the view `r` of elements of the type `u`, which
gives a value of the type `v`. -/
def viewCall (f : Name) (u : Ty) (r : TypedArg) (v : Ty) : Expr × Option Ty :=
  (.call (functionName f [Print.tyText (.listIter u (.view .inferred))]) [borrowedTransfer r.1], some v)

/-- The call of `sort` on the inferred arguments `rs`, the first of the type
`t`: a list or an array in a place that can change, or a view of elements that
can, a function that orders the elements, which `<` orders otherwise, and at last
whether equal elements keep their order. -/
def TyEnv.sortCall (prog : Program) (env : TyEnv) (t : Ty) (rs : List TypedArg) : Option (Expr × Option Ty) := do
  let (e, _) :: rest := rs | none
  let order := rest.dropLast
  let stable := rest.getLast?.any (·.1 matches .bool true)
  let (row, u) ← match t, e with
    | .list u, .place p | .array u _, .place p => if env.freePlace prog p then some (t, u) else none
    | .listIter u (.view _), _ => if env.mutableAt prog e then some (.listIter u (.view .inferred), u) else none
    | _, _ => none
  guard (copyingOf prog u != .none)
  let texts ← match order with
    | [] => if comparedAndCopied prog u then some [] else none
    | (_, some f) :: _ => if ordersValues u f then some [Print.tyText f] else none
    | _ => none
  let name := if stable then "sort_stable" else "sort"
  pure (.call (functionName name (Print.tyText row :: texts)) (rs.dropLast.map (borrowedTransfer ·.1)), some .noneType)

/-- The call of the function `f` of numbers (`mathShape?`) on the inferred
arguments `rs`, the first of the type `t`, a number or a vector, when a
declaration takes them. Where `f` is not defined on such numbers, the call
breaks a condition of its instance (`mathConstrains`), or fits none. -/
def TyEnv.numbersCall (prog : Program) (env : TyEnv) (f : Name) (t : Ty) (rs : List TypedArg) :
    Option (Expr × Option Ty) := do
  let v ← t.vector?
  guard (v.length == 1 || mathOnVectors f)
  let (ts, u) ← mathTypes? f v
  if mathTakes f v.lane then callFor prog env f ts rs u else do
    guard (mathConstrains f)
    let (call, _) ← callFor prog env f ts rs u
    let .call _ es := call | none
    pure (vectorCall { fn := f, self := v } es)

/-- The call of the function `f` of `std.math` on the inferred arguments
`rs`, the first of the type `t`, when a declaration takes them. -/
def TyEnv.mathCall (prog : Program) (env : TyEnv) (f : Name) (t : Ty) (rs : List TypedArg) :
    Option (Expr × Option Ty) :=
  let same (n : Nat) (fits : Bool) := if fits then callFor prog env f (List.replicate n t) rs .int else none
  match f with
  | "gcd" | "lcm" => match t, rs with
    | _, [(.list _ (_ :: _ :: _), _)] => none
    | .listIter .int (.view _), [r] => some (viewCall f .int r .int)
    | .list .int, _ | .array .int _, _ => same 1 true
    | t, _ => same rs.length (t == .int)
  | "factorial" => same 1 (t == .int)
  | "comb" | "perm" => same 2 (t == .int)
  | f => env.numbersCall prog f t rs

/-- The call of the function `f` of `blockFunctions` on the inferred arguments
`rs`, the first of the type `t`, when they fit: pointers to values of one type,
the first of which may change them unless `f` compares, a byte, and how many
values. -/
def TyEnv.blockCall (prog : Program) (env : TyEnv) (f : Name) (t : Ty) (rs : List TypedArg) :
    Option (Expr × Option Ty) := do
  let .listIter u (.pointer k _) := t | none
  let changes := k != .reading
  let to := rs.head?.toList.map (borrowedTransfer ·.1)
  let number (r : TypedArg) := argumentFor prog env .int r
  let call (es : List Expr) (v : Ty) := (.call (functionName f [Print.tyText u]) (to ++ es), some v)
  match f, rs.drop 1 with
  | "unsafe_memcpy", [q, n] | "unsafe_memmove", [q, n] | "unsafe_memcmp", [q, n] => do
    let some (.listIter v (.pointer ..)) := materialized q.1 q.2 | none
    guard (u == v && (changes || f == "unsafe_memcmp"))
    pure (call [borrowedTransfer q.1, ← number n] (if f == "unsafe_memcmp" then .int else .noneType))
  | "unsafe_uninit_move_n", [q, n, b] | "unsafe_uninit_copy_n", [q, n, b] => do
    let some (.listIter v (.pointer l _)) := materialized q.1 q.2 | none
    guard (u == v && changes && (l != .reading || f == "unsafe_uninit_copy_n"))
    guard (f == "unsafe_uninit_move_n" || copyingOf prog u != .none)
    pure (call [borrowedTransfer q.1, ← number n, ← argumentFor prog env .bool b] .noneType)
  | "unsafe_memset", [x, n] => do
    guard changes
    pure (call [← argumentFor prog env (.num (.int .uint8)) x, ← number n] .noneType)
  | "unsafe_memset_zero", [n] | "unsafe_destroy_n", [n] => do
    guard changes
    pure (call [← number n] .noneType)
  | _, _ => none

/-- The call of the function `f` of the prelude on the inferred arguments
`rs`, the first of the type `t`, when a declaration takes them. -/
def TyEnv.fittingCall (prog : Program) (env : TyEnv) (f : Name) (t : Ty) (rs : List TypedArg) :
    Option (Expr × Option Ty) :=
  let number := t matches .num (.int _) | .num (.float _)
  match f, rs.length with
  | "min", n | "max", n =>
    -- A special format lacks these by the constraint by which it lacks `+`.
    if let ([a, b], .num (.special _)) := (rs, t) then some (.binary .add a.1 b.1, some t) else
    if comparedAndCopied prog t then callFor prog env f (List.replicate n t) rs t else none
  | "abs", 1 =>
    if number then callFor prog env f [t] rs t else do
      guard (conformsTo prog t "Absable")
      let (_, fd) ← declaredMethod prog (some t) "__abs__"
      callFor prog env f [t] rs fd.result
  | "round", n =>
    if number && n ≤ 2 then callFor prog env f ([t, .int].take n) rs t
    else if n == 2 && t.vector?.isSome then env.numbersCall prog f t rs else do
      guard (n == 1 && conformsTo prog t "Roundable")
      let (_, fd) ← declaredMethod prog (some t) "__round__"
      callFor prog env f [t] rs fd.result
  | "divmod", 2 => do
    guard number
    callFor prog env f [t, t] rs (.struct (tupleName [Print.tyText t, Print.tyText t]))
  | "pow", 3 => if t matches .num (.int _) then callFor prog env f [t, t, t] rs t else none
  | "swap", 2 => do
    guard (!lacksBound prog t "Movable")
    let text := if t matches .struct _ then closedText t else Print.tyText t
    pure (.call (functionName f [text]) (rs.map (borrowedTransfer ·.1)), some .noneType)
  | "deinit", 1 => do
    let ends := conformsTo prog t "Deinitable" || t matches .num _ | .bool | .string
    pure (if ends then .call (functionName f [Print.tyText t]) (rs.map (·.1)) else .call chainMisfit (unmoved prog rs), some .noneType)
  | "chr", 1 => if t == .int then callFor prog env f [t] rs .string else none
  | "any", 1 | "all", 1 =>
    if number || t == .num .bool then callFor prog env f [t] rs .bool else do
      guard (walksTruths prog t)
      match t, rs with
      | .listIter u (.view _), [r] => some (viewCall f u r .bool)
      | t, _ => callFor prog env f [t] rs .bool
  | "assert", _ => do
    guard (t == .bool)
    let us ← (rs.drop 1).mapM fun r => materialized r.1 r.2
    guard (us.all (printable prog))
    callFor prog env f (t :: us) rs .noneType
  | "repr", 1 => do
    guard (t == .noneType || printable prog t)
    if t == .noneType then return (.str "None", some .string)
    let t := (rs.head?.map (env.shownTy prog · t)).getD t
    let rs := if isView t then rs.map fun r => (r.1, some t) else rs
    -- The representation of a view tells whether it may change what it shows, which only the caller knows of a parameter.
    let unknown (x : Name) := env.lookup x matches some (.listIter _ (.view .inferred)) && rs.any (Expr.names x ·.1)
    let named := (t matches .list _ | .array ..) || (t matches .listIter _ (.view .inferred)) && !isTextSpan t && !env.readParams.any unknown
    let rs := if named then rs.map (env.heldElement prog) else rs
    let t := if named then (rs.head?.bind (·.2)).getD t else t
    if representable prog (prog.structs.length + 64) t then
      return (.call (functionName f [closedText t]) [← argumentFor prog env t (← rs.head?)], some .string)
    else pure (.call unnamedRepr (rs.map (borrowedTransfer ·.1)), some .string)
  | "exit", 1 =>
    if number || t == .bool || conformsTo prog t "Intable" then callFor prog env f [t] rs (.struct neverName) else none
  | "prefetch", 1 | "prefetch", 2 => match t with
    | .listIter (.num u) (.pointer ..) =>
      some (.call (functionName (if rs.length == 1 then f else writingAdvice) [Print.tyText (.num u)])
        ((rs.take 1).map (borrowedTransfer ·.1)), some .noneType)
    | _ => none
  | "forget_deinit", 1 => rs.head?.map fun r => (.call (functionName f [Print.tyText t]) [r.1], some .noneType)
  | "sort", 2 | "sort", 3 => env.sortCall prog t rs
  | "alloc", 1 | "dealloc", 1 => rs.head?.bind (memoryCall prog f t)
  | "hex", 2 | "bin", 2 | "oct", 2 => do
    let (t, rs) ← match t, rs with
      | .bool, (e, _) :: rs => some (Ty.int, (.unary (.cast (.int .int)) e, some Ty.int) :: rs)
      | .num (.int _), rs => some (t, rs)
      | _, _ => none
    let rs := rs.map fun (e, u) => if u == some staticText then (.call "String" [e], some .string) else (e, u)
    callFor prog env f [t, .string] rs .string
  | _, _ => env.blockCall prog f t rs <|> env.mathCall prog f t rs

/-- The call of the function `f` of `std.os` or `std.time` on the inferred
arguments `rs`, when a declaration takes them (#1906). A parameter that owns
its value takes what a transfer gives. -/
def TyEnv.systemCall (prog : Program) (env : TyEnv) (f : Name) (rs : List TypedArg) :
    Option (Expr × Option Ty) := do
  let f := if f == "sleep" && rs.any fun r => materialized r.1 r.2 == some .int then wholeSleep else f
  let sig ← systemFunctionSig f
  guard (sig.params.length == rs.length)
  let es ← (sig.params.zip rs).mapM fun (p, r) => do
    match p.conv, ← argumentFor prog env p.ty r with
    | .owned, .place (.transferred q) => some (.transfer q)
    | _, e => some e
  pure (.call (systemCallee f) es, some sig.result)

/-- The callee of the square root in the text of complex numbers (#2507), which a program that has them
need not import. -/
def complexRoot : Name := "$complexRoot"

/-- Whether `f` names a function of the library that `TyEnv.functionCall`
reads: one of the prelude, or one of `importedFunctions` that the program
imports. -/
def libraryNames (prog : Program) (f : Name) : Bool :=
  (libraryFunctions.contains f || iteratorFunctions.contains f || f == "reversed") && builtinName prog f ||
    importedFunctions.contains f && prog.imported.contains f

/-- What `gcd` and `lcm` give without an argument. -/
def divisorOfNone : Name → Option Int
  | "gcd" => some 0
  | "lcm" => some 1
  | _ => none

/-- Whether a call of `f` on the numbers `rs` fails since the first of them has
a type for which `f` is not declared (`MojoGrimoire.Check.numbersOfKind`). -/
def unmet (f : Name) (rs : List TypedArg) : Bool :=
  let ts := (if f == "isclose" then rs.take 2 else rs).map fun r => materialized r.1 r.2
  (mathSig f).any (·.params.length == rs.length) && ts.all (·.any (·.vector?.isSome)) &&
    (ts.head?.join.bind Ty.vector?).any fun v => (numbersOfKind f).any fun float =>
      if float then !(v.lane matches .float _) else !v.lane.isInt

/-- The call of the library's function that `callee` names (`givenCallee`,
`libraryNames`) on the inferred arguments `args`: that of the declaration that takes them. One that
none takes is a call of a function that no overload fits, or of the one
declaration (`MojoGrimoire.Check.unfitSig`). An argument without a type has an
error of its own. An iterator that a loop is `walking` is no value. -/
def TyEnv.functionCall (prog : Program) (env : TyEnv) (callee : Name) (args : Thunk (List TypedArg))
    (walking : Bool := false) : Option (Expr × Option Ty) := do
  let (given, f) := if callee == complexRoot then ([], "sqrt") else givenNames callee
  guard (callee == complexRoot || f == Core.assertCall || libraryNames prog f)
  let some rs := settled f given args.get
    | return (.call (noMatchName f) (args.get.map (borrowedTransfer ·.1)), none)
  let whole := fun r : TypedArg => (r.2.bind Ty.vector?).any fun v => !(v.lane matches .float _)
  if callee == complexRoot && rs.any whole then
    return (.call (unmetMark ++ complexRoot) (rs.map (borrowedTransfer ·.1)), rs.head?.bind (·.2))
  if rs.isEmpty then if let some k := divisorOfNone f then return (.int k, some .int)
  if f == "pow" then if let [a, b] := rs then
    -- Of a whole number that is written out `pow` takes an `Int`.
    let a : TypedArg := if (materialized a.1 a.2 == some .int) && (literalNumber? a.1).isSome then (.unary (.cast (.int .int)) a.1, some .int) else a
    if rs.all fun r => (materialized r.1 r.2).any (· matches .num _) then return env.binary prog .pow a.1 b.1 a b
  let fitting := do
    let r ← rs.head?
    env.fittingCall prog f (← materialized r.1 r.2) rs
  if let some r := env.systemCall prog f rs <|> fitting then return r
  if let some r := env.iteratorCall prog f (if f == "reversed" then rs else rs.map (walkedEntries prog)) (argumentFor prog env .int) then
    return if walking then r else env.iteratorValue prog r
  if (mathSig f).isSome then
    let mark := if unmet f rs then unmetMark else misfitMark
    return (.call (mark ++ f) (rs.map (borrowedTransfer ·.1)), none)
  if (unfitSig f).isSome then
    guard (iterationFunctions.contains f)
    return (.call f (rs.map (borrowedTransfer ·.1)), none)
  -- An iterator among the arguments is no value, but what it walks is.
  let values := if ("reversed" :: iteratorFunctions ++ iterationFunctions).contains f then rs.flatMap (iteratorLeaves 64 ·.1) else rs.map (·.1)
  pure (.call (noMatchName f) (values.map borrowedTransfer), none)

/-- The functions of the prelude whose one type a call may write in
brackets. -/
def typedFunctions : List Name := ["min", "max", "abs", "divmod", "swap", "any", "all", "repr"] ++ allocationFunctions

/-- The type that the expression `a` in brackets writes. -/
def bracketType (prog : Program) (a : Expr) : Except CheckError Ty :=
  let named := typeArgTy prog (typeArgText a)
  match a with
  | .call c [.list t []] => if c == typeCall then .ok t else named
  | _ => named

/-- The call of a function of the prelude with a type in brackets, such as
`max[T](…)`, whose callee is `c`: `infer` gives the arguments for the
parameters. The functions that are not in `typedFunctions` have no such
declaration. -/
def explicitFunction (prog : Program) (c : Expr) (infer : List Param → List Expr) : Option (Expr × Option Ty) := do
  let .place (.index (.var f) a) := c | none
  guard (libraryFunctions.contains f && builtinName prog f || allocationFunctions.contains f && prog.imported.contains f)
  let unfit := pure (.call (if (unfitSig f).isSome then f else noMatchName f) (infer []), none)
  if !typedFunctions.contains f then unfit else
  let some t := (match a with
    | .call v [] => ((typeValue? v).map (Expr.place <| .var ·)).elim none (bracketType prog · |>.toOption)
    | .place (.index ..) | .call "$type" _ => typeOperand? prog a
    | a => (bracketType prog a).toOption) | unfit
  let t := if f == "alloc" then layoutTy t else if f == "dealloc" then allocationTy t else t
  let conv : Conv := if f == "swap" then .mutable else if f == "dealloc" then .owned else .read
  let args := infer (List.replicate (infer []).length ⟨conv, "x", t⟩)
  (TyEnv.fittingCall prog { vars := [], resolved := {} } f t (args.map (·, some t))) <|> unfit

end MojoGrimoire.Parse
