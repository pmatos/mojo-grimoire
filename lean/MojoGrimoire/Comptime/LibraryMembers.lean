import MojoGrimoire.Check.Binding
import MojoGrimoire.Check.LibraryNames
import MojoGrimoire.Check.MemberKinds
import MojoGrimoire.Check.TypeMembers
import MojoGrimoire.Comptime.Lookups

/-!
The members that extensions give the types of the library (#2503).

They stand in the program as functions and constants of the file (`libraryMemberName`). A use of such a member
becomes a call of that function, with what the type of the value has for the parameters of the type. Where
the type has a member of that name too, a call goes to the one that takes its arguments, and to none
when both do.
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- The functions that are the member `m` of the type `target` of the library, each with its key, that
the body being read sees. -/
def State.libraryDecls (st : State) (target m : Name) : List (Name × FunDecl) :=
  let g := libraryMemberName st.source.mark target m
  let found := (st.source.funs.filter (·.name == g)).zipIdx.map fun (fd, i) => (overloadName g i, fd)
  if !st.checking then found else
  found.filter fun (key, _) => (st.source.extensionOf key).any fun n =>
    st.source.extensions.any fun e => e.number == n && st.source.sees st.place e

/-- Whether the function `fd` with the key `key` takes the arguments `args`, whose types are `types`, after
`before` arguments. -/
def takesArguments (st : State) (key : Name) (fd : FunDecl) (before : Nat) (args : List Expr) (types : List (Option Ty)) : Bool :=
  let fs := (formals ((st.source.markers.lookup key).getD {}) ((st.source.defaults.lookup key).getD []) fd.params).drop before
  let known : Ty → Bool
    | .list _ | .bool | .string | .num _ => true
    | _ => false
  match bindArgs fs (args.map keywordOf?) with
  | .ok slots => ((fd.params.filter (·.conv != .out)).drop before |>.zip slots).all fun (p, i) =>
      match i.bind fun i => (types[i]?).join with
      | some t => !(known t && known p.ty) || t == p.ty || (t.isNum && p.ty.isNum)
      | none => true
  | .error _ => false
where
  keywordOf? : Expr → Option Name
    | .call f [_] => keywordName? f
    | _ => none

/-- What the type `t`, which an extension names `target`, has for the parameters of that type, as arguments in brackets of
one of its members. -/
def typeArguments (st : State) (target : Name) (t : Ty) : List Expr :=
  if isLiteralName target then [] else
  let ps := ((libraryParams.lookup target).getD []).map (·.1)
  let one (x : Name) : Meaning → List Expr
    | .type u => [named x (typeValue u)]
    | .value e _ => [named x e]
    | .types _ ts _ => ts.map typeValue
    | _ => []
  if ps.any (·.startsWith "*") then ((tupleParts? st.out t).getD []).map typeValue else
  match t with
  | .listIter u _ => [named "T" (typeValue u)]
  | t => ((ps.zip ((valuesOf st target t).getD [])).map fun (x, _, m) => one x m).flatten
where
  named (x : Name) (e : Expr) : Expr := keywordArg (x ++ st.source.mark ++ "p") e
  isLiteralName (target : Name) : Bool := isLiteralTarget target

/-- The call of the function `g` with `args`, and in brackets `brackets`. -/
def bracketCall (g : Name) (brackets args : List Expr) : Expr :=
  if brackets.isEmpty then .call g args else .callValue .unknown (.place (.index (.var g) (match brackets with
    | [e] => e
    | es => indices es))) args

/-- The value at the place `p` as an argument. -/
def placeArgument : Place → Expr
  | .deref _ e => e
  | .transferred p => .transfer p
  | p => .place p

/-- The type of the library of the value at `p`, or `p` itself where it names a type, by the name that an
extension gives it, and the type. A literal has one of its own. -/
def extendedAt (r : Reader) (sc : Scope) (p : Place) : M (Option (List Name × Ty × Bool)) := do
  let st ← get
  let type? ← namedAt? r sc p
  let isStatic := type?.isSome
  let bareType? : Option Name := match p with
    | .var x => if st.extended.contains x && (sc.names.lookup x).isNone then some x else none
    | _ => none
  if let some x := bareType? then if !isStatic then return some ([x], .struct x, true)
  let some t ← type?.elim (receiverTy r sc p) (some <$> sequence ·) | return none
  let names := match p with
    | .deref _ (.int _) => ["IntLiteral"]
    | .deref _ (.num _) => ["FloatLiteral"]
    | .deref _ (.str _) => ["StringLiteral"]
    | .var "None" => []
    | _ => (libraryName? t).toList
  let names := names.filter st.extended.contains
  return if names.isEmpty then none else some (names, t, isStatic)
where
  /-- The type of a list or an array that the brackets of a name write. -/
  sequence (t : Ty) : M Ty := do
    let .struct x := t | return t
    unless (genericOf? x).any ["List", "Array"].contains do return t
    let toks := (lex x).toOption.getD []
    let .ok (t, _) := (annotation (10 * toks.length + 100)).run (textState x toks) | return t
    r.ty sc t

/-- Whether the type `t` of the library has its own member `m`, and that takes the arguments `args`, whose types are
`types`. The other operand of an operator has the type of the first, or is a text as that is. -/
def ownTakes (st : State) (t : Ty) (m : Name) (args : List Expr) (types : List (Option Ty)) : Bool :=
  match libraryMethod t m with
  | [] => (libraryKind? t m <|> memberKind? st.out t m).isSome && (args.isEmpty || (operatorArity m).isSome && operand)
  | forms => operand && forms.any fun fs => (bindArgs fs (args.map takesArguments.keywordOf?)).isOk
where
  operand : Bool := match types with
    | [some u] => !["__iadd__", "__add__", "__eq__", "__ne__"].contains m || u == t || t == .string && (u matches .str _)
    | _ => true

/-- The call of the member `m` of `p` with `brackets` and `args`, if an extension gives it. -/
def extendedCall? (r : Reader) (sc : Scope) (p : Place) (m : Name) (brackets args : List Expr) : M (Option Expr) := do
  let some (names, t, isStatic) ← extendedAt r sc p | return none
  let st ← get
  let found := names.map fun target => (target, st.libraryDecls target m)
  let some (target, decls) := found.find? (!·.2.isEmpty) | return none
  let isMethod (key : Name) (fd : FunDecl) := !isStatic && !(st.source.decorators.lookup key).any (isStaticMember ·)
    && !fd.params.isEmpty
  let types ← args.mapM fun a => do match a with
    | .call f [x] => if (keywordName? f).isSome then typeOf sc x else typeOf sc a
    | a => typeOf sc a
  let fitting := decls.filter fun (key, fd) => takesArguments st key fd (if isMethod key fd then 1 else 0) args types
  let own := (libraryKind? t m <|> memberKind? st.out t m).isSome || !(libraryMethod t m).isEmpty
  if own && fitting.isEmpty then return none
  if own && ownTakes st t m args types then return some (← erroneous sc (.ambiguousCall m))
  let some (key, fd) := fitting.head? <|> decls.head? | return none
  let receiver := if isMethod key fd then [placeArgument p] else []
  let given := if t matches .struct "List" | .struct "Array" | .struct "SIMD" then [] else typeArguments st target t
  let own := ((signature? st.source key).getD {}).params
  let shadows := ((libraryParams.lookup target).getD []).filter fun (x, _) => own.any (·.name == x)
  if let some (x, _) := shadows.find? fun (x, bound) => own.any fun q => q.name == x &&
      q.bounds.any fun b => b != "AnyType" && !(bound.splitOn " & ").contains b then
    return some (← erroneous sc (.typeMismatch (.struct x) (.struct "AnyType")))
  let given := given ++ shadows.filterMap fun (x, _) =>
    ((valuesOf st target t).getD []).findSome? fun (y, v) => if x != y then none else match v with
      | .type u => some (keywordArg x (typeValue u))
      | .value e _ => some (keywordArg x e)
      | _ => none
  return some (bracketCall (libraryMemberName st.source.mark target m) (given ++ brackets) (receiver ++ args))
where
  isStaticMember (ds : List Decorator) : Bool := ds.any fun d => d.name == extensionDecorator && (d.args.getD []).length > 1

/-- The constant `m` of the type that `p` names or of the value there, if an extension gives it. -/
def extendedConstant? (r : Reader) (sc : Scope) (p : Place) (m : Name) : M (Option Place) := do
  let st ← get
  if !st.source.constants.any (·.name.startsWith (m ++ st.source.mark ++ "l")) then return none
  let some (names, t, _) ← extendedAt r sc p | return none
  return names.findSome? fun target =>
    let g := libraryMemberName st.source.mark target m
    (st.source.constants.find? (·.name == g)).map fun c =>
      if c.sig.params.isEmpty then .var g else .index (.var g) (match typeArguments st target t with
        | [e] => e
        | es => indices es)

/-- The place `p`, or the constant of the file that it is when an extension gives it to a type of the library. -/
def libraryPlace (r : Reader) (sc : Scope) (p : Place) : M Place := do
  if (← get).extended.isEmpty then return p
  match p with
  | .field q m => return (← extendedConstant? r sc q m).getD p
  | .var x =>
    let some (_, parts) := nameParts x | return p
    let some (.member m) := parts.getLast? | return p
    return (← extendedConstant? r sc (.var (x.dropEnd (m.length + 1)).toString) m).getD p
  | _ => return p

/-- The value of the type `t` that an initializer of an extension makes of the arguments `args`, if one takes them and
no other does. -/
def extendedInit? (t : Ty) (args : List Expr) : M (Option Expr) := do
  let st ← get
  let some target := (libraryName? t).filter st.extended.contains | return none
  if args.all fun a => (takesArguments.keywordOf? a).isNone then return none
  let fitting := (st.libraryDecls target "__init__").filter fun (key, fd) => takesArguments st key fd 0 args []
  if fitting.isEmpty then return none
  return some (bracketCall (libraryMemberName st.source.mark target "__init__") (typeArguments st target t) args)

/-- The expression `e` where a member that an extension gives a type of the library is a function or a constant of the
file. -/
def libraryMembers (r : Reader) (sc : Scope) (e : Expr) : M Expr := do
  let st ← get
  if st.extended.isEmpty then return e
  match e with
  | .method p m args => match bracketed? (.var m) with
    | some (n, brackets) => return (← extendedCall? r sc p n (brackets.map written) args).getD e
    | none => return (← extendedCall? r sc p m [] args).getD e
  | .callValue _ (.place (.index (.field q m) i)) args => return (← extendedCall? r sc q m ((indices? i).getD [i]) args).getD e
  | .place p => .place <$> libraryPlace r sc p
  | .callValue _ (.place (.field q m)) args => return (← extendedCall? r sc q m [] args).getD e
  | .listInit t args => return (← extendedInit? (.list t) args).getD e
  | .callValue _ (.place p) args => called p args
  | .call f args =>
    if let [.place p, x] := args then
      if let some (_, op) := augOps.find? (·.1 == f) then return (← extendedCall? r sc p (inPlaceMethod op) [] [x]).getD e
    called (.var f) args
  | _ => return e
where
  written : BracketArg → Expr
    | (some x, e) => keywordArg x e
    | (none, e) => e
  called (p : Place) (args : List Expr) : M Expr := do
    let e := e
    if let some t ← namedAt? r sc p then return (← extendedInit? t args).getD e
    match ← r.known sc p with
    | some .dynamic => return (← extendedCall? r sc p "__call__" [] args).getD e
    | _ => return e

end MojoGrimoire.Comptime
