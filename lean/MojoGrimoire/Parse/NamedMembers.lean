import MojoGrimoire.Core.Moves
import MojoGrimoire.Parse.IndexerSource
import MojoGrimoire.Parse.ListConstructors
import MojoGrimoire.Parse.VariantValues

/-!
Members of a type called by their names (#1284, #1331, #1459).

`p.__init__(a)` makes a new value, `P(a)`, and leaves `p` as it is: the place
only says which type is meant, and is not even used. `P.__init__(a)` is the same.
A method of a built-in type named on the type, `Int.__add__(a, b)`, is that method
of its first argument, `a.__add__(b)`, and the methods of the operators of a number
are the operators. So is a method of a generic type, `Optional.value(a)`.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The type that the place `p` names, when it is the name of one and of no
variable. -/
def TyEnv.namesType? (prog : Program) (env : TyEnv) : Place → Option Ty
  | .var x =>
    if (env.lookup x).isSome then none
    else if (findStruct prog x).isSome then some (.struct x)
    else if !builtinName prog x then none
    else match namedType x with
      | .struct _ | .noneType => none
      | t => some t
  | _ => none

/-- Whether no number or Boolean is made of a value of the type `t`: a list, an
array or a range. -/
def makesNoNumber : Ty → Bool
  | .list _ => true
  | .array u n => n != 1 || makesNoNumber u
  | t => (rangeType? t).isSome

/-- The value `T(args)` of the type `t`, whose name no variable hides. The
arguments may have keywords. A number or a Boolean that `args` do not make is
left to the call of `__init__`, whose overloads they do not fit. -/
def TyEnv.construction (prog : Program) (env : TyEnv) (t : Ty) (args : List Expr) : Option Expr :=
  let call (f : Name) := if (env.lookup f).isSome then none else some (bindCall prog env f args)
  match t with
  | .struct s =>
    if isOptionalName s && args.length < 2 then some (.list t args)
    else if (findStruct prog s).isSome then call s else none
  | .string => call "String"
  | .int | .bool | .num _ =>
    let fits := args.all fun a => (inferExpr prog env .unknown (splitKeyword a).2).2.any (!makesNoNumber ·)
    if fits then call (Print.tyText t) else none
  | .list _ => if args.isEmpty then some (.list t []) else none
  | .array .. => if args.isEmpty then defaultArray prog (Print.tyText t) else call (Print.tyText t)
  | _ => none

/-- The view that the call `p.__init__(args)` makes of a view `p` of the type `t`, which stays as
it is: with no argument one of no elements, at the place of `p`, and else what `Span(args)`
is, which takes a list or an array (#1597). -/
def TyEnv.viewInit? (prog : Program) (env : TyEnv) (t : Ty) (p : Place) (args : List Expr) : Option Expr := do
  guard ((t matches .listIter _ (.view _)) && !isTextSpan t)
  if args.isEmpty then return .method p "__getitem__[i:i:]" [.int 0, .int 0]
  guard (p.isPath && (env.lookup "Span").isNone)
  let fits := args.length == 1 && args.all fun a => (inferExpr prog env .unknown a).2.any fun u =>
    u matches .list _ | .array ..
  pure (.call (if fits then "Span" else methodCallee (typeName t) (operatorNoMatch "__init__")) args)

/-- The value that the receiver `p` of a call stands for. -/
def receiverValue : Place → Expr
  | .deref _ e => e
  | p => .place p

/-- The operators of numbers that give a number. -/
def numberOperators : List BinOp :=
  [.add, .sub, .mul, .floorDiv, .mod, .div, .pow, .bitAnd, .bitOr, .bitXor, .shiftLeft, .shiftRight]

/-- The comparisons of numbers. -/
def numberComparisons : List BinOp := [.eq, .ne, .lt, .le, .gt, .ge]

/-- The operator that the method `m` of a value of the type `t` is, and whether
the receiver is its right operand. A Boolean has only a few of them. The short
names of the comparisons are methods of vectors (`vectorMethod`). -/
def namedOperator? (t : Ty) (m : Name) : Option (BinOp × Bool) :=
  let has (op : BinOp) := t != .bool || [.bitAnd, .bitOr, .bitXor, .eq, .ne, .lt, .le, .gt, .ge].contains op
  ((numberOperators ++ numberComparisons).find? fun op => has op && binaryMethod op == m).map (·, false)
    <|> (numberOperators.find? fun op => has op && reflectedMethod op == m).map (·, true)

/-- The function of the prelude that the method `m` of a number stands for. -/
def namedFunction? : Name → Option Name
  | "__bool__" => some "Bool"
  | "__int__" => some "Int"
  | "__float__" => some "Float64"
  | "__abs__" => some "abs"
  | "__round__" => some "round"
  | "__divmod__" => some "divmod"
  | _ => none

/-- Whether `e` is a number written out, with any signs before it. -/
def writtenNumber : Expr → Bool
  | .unary _ e => writtenNumber e
  | e => (literalNumber? e).isSome

/-- What the call `p.m(args)` of a method of the number or the Boolean `p` is: an
operator on it, whose other operand is of its type or a literal, or a call of
a function. A reflected operator evaluates its receiver first, so on any but a
variable or a field it is a call of a function that takes both. -/
def TyEnv.numberMethod (prog : Program) (env : TyEnv) (p : Place) (m : Name) (args : List Expr) :
    Option Expr := do
  guard (args.all fun a => (splitKeyword a).1.isNone)
  let x := receiverValue p
  let t ← (inferExpr prog env .unknown x).2
  guard (t matches .int | .num _ | .bool || m == "__mlir_index__" && t.vector?.isSome)
  if m == "__mlir_index__" then
    guard (t != .bool && (findStruct prog machineIndexName).isSome)
    if !args.isEmpty then return .call (MlirFault.count.mark ++ m) (x :: args)
    -- A number that is no integer is no index, of a list either, and so is no vector.
    if t matches .struct _ then return .call MlirFault.mismatch.mark [x]
    return .call machineIndexName [if t matches .num (.float _) | .struct _ then
      .place (.index (.deref "$ref" (.list (.list .int) [.int 0])) x) else .call "Int" [x]]
  if let some f := namedFunction? m then
    -- A literal has a type of its own, which has few of these methods.
    guard (!writtenNumber x || m == "__int__" || m == "__bool__" || (m == "__float__" && t matches .num (.float _)))
    guard (t != .bool || ["Bool", "Int", "Float64"].contains f)
    guard (builtinName prog f && (env.lookup f).isNone && args.length ≤ 1)
    return .call f (x :: args)
  match args with
  | [] =>
    let op ← [UnOp.neg, .pos, .invert].find? (unaryMethod · == m)
    guard (t != .bool || op == .invert)
    pure (.unary op x)
  | [a] =>
    let (op, reflected) ← namedOperator? t m
    let u := (inferExpr prog env t a).2
    guard (a matches .int _ | .num _ || u matches some .int | some (.num _) ||
      op != .pow && (u matches some .bool | some .string | some (.str _)))
    if reflected then
      if p.isPath then pure (.binary op a x)
      else pure (.call (functionName m [Print.tyText t]) [x, (inferExpr prog env t a).1])
    else pure (.binary op x a)
  | _ => none

/-- The error of an argument of the type `u` where a parameter has the type `t`. -/
def misfitOf (t : Ty) (u : Option Ty) : Expr :=
  .call misraisedCall [typeOperand t, typeOperand (u.getD .unknown)]

/-- The augmented assignment to the number `p` that `p.m(a)` is, for the method
of one, such as `__iadd__`. A power in place takes an `Int` only, which the
assignment checks. -/
def TyEnv.numberUpdate (prog : Program) (env : TyEnv) (p : Place) (m : Name) (a : Expr) : Option Expr := do
  let (f, op) ← augOps.find? fun (_, op) => m == "__i" ++ ((binaryMethod op).drop 2).toString
  let _ ← env.numberMethod prog p (binaryMethod op) [if op == .pow then .int 1 else a]
  pure (.call f [.place p, a])

/-- The arguments `args` of the call `p.m(args)` of a method of a number, or of
one named on its type, in the order of its parameters and without their names
(`numberParameters`). Those that do not bind stay as they are. -/
def TyEnv.numberArgs (prog : Program) (env : TyEnv) (p : Place) (m : Name) (args : List Expr) : List Expr :=
  let (names, values) := (args.map splitKeyword).unzip
  if names.all (·.isNone) then args else
  let named := env.namesType? prog p
  let forms := ((named <|> (inferExpr prog env .unknown (receiverValue p)).2).map (libraryMethod · m)).getD []
  let forms := if named.isSome then forms.map (required ["self"] ++ ·) else forms
  match env.library? prog forms m names values with
  | some (g, vs, []) => if g == m then vs else args
  | _ => args

/-- Whether the name `x` is that of a generic type of the library, `List` or `Optional[Int]`, that the
file knows. -/
def namesGeneric (prog : Program) (x : Name) : Bool :=
  let g := genericHead x
  (openTypes.contains g || g == "Tuple" || (libraryArity g).isSome && (!importedGenerics.contains g || prog.imported.contains g)) &&
    (findStruct prog g).isNone

/-- What the call `x.m(r, …)` of a method of the generic type `x` of the library is, with the arguments
after `r` in `rest`: the method `m` of `r`, when the type of `r` is `x`, or `x` with some arguments when
it has none. A list literal is a `List` there. An array is none, and any other `r` is a `typeMismatch`,
or fits none of several methods `m`. -/
def TyEnv.genericMethod (prog : Program) (env : TyEnv) (x m : Name) (r : Expr) (rest : List Expr) : Option Expr := do
  let u ← (inferExpr prog env .unknown r).2
  let (r, u) : Expr × Ty := match r, u with
    | .list .., .array t _ => if genericHead x == "List" then ((inferExpr prog env (.list t) r).1, .list t) else (r, u)
    | _, _ => (r, u)
  let text := Print.tyText u
  if x == text || x == genericHead text then
    return bindMethod prog env (match r with | .place q => q | r => .deref "$ref" r) m rest
  let kind ← typeKind? prog x m
  guard kind.isMethod
  pure (if kind == .overloaded then .call (noMatchName m) (r :: rest.map (splitKeyword · |>.2)) else misfitOf (.struct "AnyType") (some u))

/-- What the call `p.m(args)` of a member that is no method is, for a list, an array or a view at
`p`: a value of the type that `T` stands for, and an error where the member is a constant. -/
def TyEnv.typeMemberCall (prog : Program) (env : TyEnv) (p : Place) (m : Name) (args : List Expr) :
    Option Expr := do
  guard p.isPath
  let t ← env.placeTy prog p
  let u ← match t with
    | .list u | .array u _ | .listIter u (.view _) => some u
    | _ => none
  guard !isTextSpan t
  match ← memberKind? prog t m with
  | .type =>
    guard (m == "T")
    env.construction prog u args
  | .constant => some (.callValue .unknown (.bool true) args)
  | _ => none

/-- The call `T.from_bytes(bs)` for the type `t` of numbers, named `m` with its
brackets, on the bound arguments `args`: an operation on an array of bytes, as
long as the type of `bs` or the literal is. -/
def bytesRead? (t : Ty) (m : Name) (infer : Ty → Expr → Option Ty) (args : List Expr) : Option Expr := do
  let ("from_bytes", given) ← laneArgs? m | none
  let v ← t.vector?
  let _ ← v.bytes?
  let [e] := args.map (splitKeyword · |>.2) | none
  let n ← match e with
    | .list .unknown es => some es.length
    | e => match infer .unknown e with
      | some (.array _ n) => some n
      | _ => v.bytes?
  pure (.call { fn := "from_bytes", args := [← greatestFirst? given, n], self := v : VectorCall }.name [e])

/-- Whether the method `m` of the built-in type `t` takes no call with `n` arguments after its
receiver, whatever their types. -/
def refusesCount (prog : Program) (t : Ty) (m : Name) (n : Nat) : Bool :=
  if t.isNum && (namedOperator? t m).isSome then n != 1 else
  if t.isNum && [UnOp.neg, .pos, .invert].any (unaryMethod · == m) then n != 0 else
  let forms := libraryMethod t m
  if !forms.isEmpty then forms.all fun ps => !ps.any (·.takesMany) && (ps.filter (·.kind != .keyword)).length < n else
  if t == .string && (textWriterBase m).isNone then (StringOp.ofMethod m).any (·.signature.params.length ≤ n) else
  match methodSig prog t m n with
  | .ok sig => sig.params.length < n
  | .error (.arityMismatch ..) => true
  | .error _ => false

/-- Whether an initializer of the type `t` takes the bound arguments `args`, so far as their
types are known. One that takes any number of arguments counts as such, and so do those that
copy or move a value and those of the library's generic types. -/
def TyEnv.initTakes (prog : Program) (env : TyEnv) (t : Ty) (args : List Expr) : Bool :=
  let cs := match t with
    | .struct s => if isAppliedName s then [] else (findStruct prog s).elim [] (initCallees prog)
    | _ => []
  let (names, values) := (args.map splitKeyword).unzip
  let known := Thunk.mk fun _ => values.map (env.knownArg prog)
  cs.isEmpty || names == [some "copy"] || names == [some "move"] || cs.any fun c => c.size.isSome || match bindArgs (c.params.map (·.2)) names with
    | .error _ => false
    | .ok filled =>
      let given := (c.params.zip filled).filterMap fun ((prm, f), i) => match i with
        | some i => (known.get[i]?).map fun a => (prm, c.argFor f.name a)
        | none => some (prm, defaultArg prm)
      (scoreArgs prog (given.map (·.1)) (given.map (·.2))).isSome

/-- Whether the value `a`, of the type `u` when nothing is expected, is a number, a Boolean or a text that is no value
of the type which the optional type `t` holds, and that nothing converts. -/
def misheld (prog : Program) (t : Ty) (a : Expr) (u : Option Ty) : Bool :=
  let plain (t : Ty) : Bool := t.isNum || t == .bool || textTy (some t)
  match (appliedArguments prog (typeName t)).bind (·.head?), u with
  | some held, some u => plain held && plain u && held != u && !(textTy (some held) && textTy (some u)) && !(held.isNum && writtenNumber a)
  | _, _ => false

/-- The value that the place `p` is where a type alone gives it and finding `p` runs something, as in `xs[0].MAX`
or `make().MAX`: the constant, once the value is found (`throughValueCall`). -/
def TyEnv.constantFound? (prog : Program) (env : TyEnv) : Place → Option Expr
  | .field p m => do
    guard (!runsNothing p)
    let t ← (inferBase prog env p).ty
    let (e, _) ← typeConstant? prog t m <|> t.vector?.bind (laneBound? · m)
    some (.call throughValueCall [.place p, e])
  | _ => none

/-- The call `p.__deinit__()` of a number or a Boolean: nothing happens, once `p` is found. -/
def TyEnv.endedNumber (prog : Program) (env : TyEnv) (p : Place) : Option Expr := do
  let t ← (inferBase prog env p).ty
  guard (t.isNum || t == .bool)
  some (.call throughValueCall [.place p, .call noneCall []])

/-- The call `p.__init__(args)` through the value `p`: a new value of its type, once `p` is found
(`throughValueCall`). Arguments that no initializer takes fit no method. -/
def TyEnv.madeThrough (prog : Program) (env : TyEnv) (p : Place) (args : List Expr) : Option Expr := do
  let t ← (inferBase prog env p).ty
  let e ← match isOptionalTy t, args with
    | true, [] => some (inferExpr prog env t (.place (.var "None"))).1
    | true, [a] => some (inferExpr prog env t a).1
    | _, _ => env.construction prog t args
  let misfits := match args with
    | [a] =>
      if isOptionalTy t then misheld prog t a (inferExpr prog env .unknown a).2
      else t matches .array .. && (splitKeyword a).1 != some "fill"
    | _ => !args.isEmpty && (isOptionalTy t || t matches .array ..)
  if misfits || !env.initTakes prog t args then return .method p (noMatchName "__init__") (args.map (splitKeyword · |>.2))
  pure (if foundFreely p then e else .call throughValueCall [.place p, e])

/-- What the call `p.m(args)` of a member by its name is instead: a new value for
`__init__`, the method of the first argument when `p` names a built-in type, a copy
for the `copy` of a struct, and an operator for its method on a number. A method
of a built-in type named on the type takes values of that type only, as its receiver
and as the other operand of an operator (`tests/sweep/named-operators/README.md`). A literal given to a method of
`String` that a literal lacks is converted to one. -/
def TyEnv.namedMember (prog : Program) (env : TyEnv) (p : Place) (m : Name) (args : List Expr) :
    Option Expr :=
  let chosen := match p with
    | .var x => if (env.lookup x).isSome then none else chosenInit? prog env (.struct x) m (args.map (inferExpr prog env .unknown))
    | _ => none
  if chosen.isSome then chosen else
  match env.namesType? prog p with
  | some t =>
    if m == "__init__" then env.construction prog t args else
    if let some e := bytesRead? t m (fun t e => (inferExpr prog env t e).2) args then e else
    match args with
    | r :: rest => do
      let literal := writtenNumber r
      let (r', u) := inferExpr prog env (if literal then t else .unknown) r
      if u != some t && !(t == .string && textTy u) then
        let known := !(t matches .struct _) || m == "copy" && (findStruct prog (typeName t)).any isLibraryDType
        guard (known && u.isSome && (memberKind? prog t m).any (·.isMethod))
        if refusesCount prog t m rest.length then return .call (misboundCallee .extra) args
        return misfitOf t u
      let (r, r', literal) := if t == .string && u matches some (.str _) && !Check.literalHasMember m
        then (r, .call "String" [r'], true) else (r, r', literal)
      let q := match r with | .place q => q | r => .deref "$ref" (if literal then r' else r)
      if m == "copy" && rest.isEmpty then
        guard (copyingOf prog t != .none && (declaredMethod prog (some t) "copy").isNone)
        if t matches .struct _ | .string then pure (.copy q) else pure r'
      else
        guard !(t matches .struct _)
        if let ([a], true, true) := (rest, t.isNum, (namedOperator? t m).isSome) then
          let v := (inferExpr prog env t a).2
          if literal && v != some t then return misfitOf t v
        pure ((env.numberMethod prog q m rest).getD (bindMethod prog env q m rest))
    | [] => none
  | none =>
    let generic := match p, args with
      | .var x, r :: rest =>
        if m != "__init__" && (env.lookup x).isNone && namesGeneric prog x && (splitKeyword r).1.isNone then
          env.genericMethod prog x m r rest
        else none
      | _, _ => none
    if generic.isSome then generic else
    if m == "__init__" then
      ((inferPlace prog env p).ty.bind (env.viewInit? prog · p args)) <|> env.madeThrough prog p args
    else if m == "__deinit__" && args.isEmpty then env.endedNumber prog p
    else env.typeMemberCall prog p m args <|> env.numberMethod prog p m args

end MojoGrimoire.Parse
