import MojoGrimoire.Check.Binding
import MojoGrimoire.Check.LibraryNames
import MojoGrimoire.Check.MemberKinds
import MojoGrimoire.Check.TypeMembers
import MojoGrimoire.Comptime.Lookups
import MojoGrimoire.Comptime.PackUses

/-!
The members that extensions give the types of the library (#2503).

They stand in the program as functions and constants of the file (`libraryMemberName`). A use of such a member
becomes a call of that function, with what the type of the value has for the parameters of the type. Where
the type has a member of that name too, a call goes to the one that takes its arguments, and to none
when both do.
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- Whether the body being read sees the extension number `n`. -/
def State.seesExtension (st : State) (n : Nat) : Bool := !st.unseen.contains n &&
  (!st.checking || st.source.extensions.any fun e => e.number == n && st.source.sees st.place e)

/-- Those of the extensions `es` that the body being read sees, in the order in which it does. -/
def State.inSight (st : State) (es : List Extension) : List Extension :=
  let place (e : Extension) := (st.source.sightOf st.place e).getD 0
  (es.filter (st.seesExtension ·.number)).mergeSort (place · ≤ place ·)

/-- The functions that are the member `m` of the type `target` of the library, each with its key, that
the body being read sees. -/
def State.libraryDecls (st : State) (target m : Name) : List (Name × FunDecl) :=
  let g := libraryMemberName st.source.mark target m
  let found := (st.source.funs.filter (·.name == g)).zipIdx.map fun (fd, i) => (overloadName g i, fd)
  found.filter fun (key, _) => (st.source.extensionOf key).any st.seesExtension

/-- The name by which a call through a trait runs the `k`th of the functions `g`, one that an extension of a type of the
library gives. -/
def witnessName (mark : String) (g : Name) (k : Nat) : Name := g ++ mark ++ "t" ++ toString k

/-- The program `p` with one more function, under a name of its own (`witnessName`), for each of several functions of one
name that an extension with a trait gives a type of the library. -/
def withLibraryWitnesses (p : Program) : Program :=
  if p.extendedLibrary.isEmpty then p else
  (p.funs.zipIdx).foldl (init := p) fun q (fd, i) =>
    let k := (p.funs.take i).countP (·.name == fd.name)
    let key := overloadName fd.name k
    if (Core.libraryMember? p.mark fd.name).isNone || p.funs.countP (·.name == fd.name) < 2 || !p.isWitness key then q else
    let name := witnessName p.mark fd.name k
    let copy {α : Type} (xs : List (Name × α)) := ((xs.lookup key).map fun x => (name, x)).toList
    { q with
      funs := q.funs ++ [{ fd with name }], generics := q.generics ++ copy p.generics
      signatures := q.signatures ++ ((p.signatures.lookup (signatureKey none fd.name k)).map fun x => (name, x)).toList
      markers := q.markers ++ copy p.markers, defaults := q.defaults ++ copy p.defaults, decorators := q.decorators ++ copy p.decorators }

/-- Whether an extension in the program `p` gives a struct that the library declares an initializer that sets the fields one by
one. It is a function here, which cannot. -/
def setsLibraryFields (p : Program) : Bool :=
  !p.extendedLibrary.isEmpty && p.funs.any fun fd =>
    p.structs.any (fun sd => fd.name == libraryMemberName p.mark sd.name "__init__") &&
    (Stmt.blockWithin fd.body).any fun
      | .assign (.field (.var x) _) _ => fd.params.any fun q => q.conv == .out && q.name == x
      | _ => false

/-- The parameters in brackets of the function with the key `key`, one of several of its name perhaps. -/
def State.bracketsOf (st : State) (key : Name) : List CtParam :=
  ((signature? st.source (signatureKey none (baseName key) ((overloadIndex key).getD 0))).getD {}).params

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
  let type? := (← namedAt? r sc p) <|> match p with
    | .deref _ (.call "$type" [.list t []]) => some t
    | .var x => if (genericOf? x).any fun h => st.extended.contains h && (sc.names.lookup h).isNone then some (.struct x) else none
    | _ => none
  let isStatic := type?.isSome
  let bareType? : Option Name := match p with
    | .var x => if st.extended.contains x && (sc.names.lookup x).isNone then some x else none
    | _ => none
  if let some x := bareType? then if !isStatic then return some ([x], .struct x, true)
  let some t ← type?.elim (receiverTy r sc p) (some <$> sequence ·) | return none
  -- Finding the type may have made the copy of a struct.
  let st ← get
  let names := match p with
    | .deref _ (.int _) => ["IntLiteral"]
    | .deref _ (.num _) => ["FloatLiteral"]
    | .deref _ (.str _) => ["StringLiteral"]
    | .var "None" => []
    | _ => (st.libraryTarget? t).toList
  let names := names.filter st.extended.contains
  return if names.isEmpty then none else some (names, t, isStatic)
where
  /-- The type that a generic type of the library and its brackets in a name write. -/
  sequence (t : Ty) : M Ty := do
    let .struct x := t | return t
    unless (genericOf? x).any fun h => (libraryParams.lookup h).isSome do return t
    let toks := (lex x).toOption.getD []
    let .ok (t, _) := (annotation (10 * toks.length + 100)).run (textState x toks) | return t
    r.ty sc t

/-- The methods `m` of the type `t` of the library where a text declares it, as that of a lock. -/
def State.textMethods (st : State) (t : Ty) (m : Name) : List FunDecl :=
  let declared : Option StructDecl := match t with
    | .struct s => (st.structs.lookup (heldStruct s)).bind fun (g, _) => st.source.structs.find? (·.name == g)
    | _ => none
  (declared.map fun sd => sd.methods.filter (·.name == m)).getD []

/-- The overloads of the method `m` of the type `t`, which an extension names `target`, each by its parameters. A struct that
the library declares in Mojo says them itself. -/
def ownForms (st : State) (target : Name) (t : Ty) (m : Name) : List (List Formal) :=
  libraryMethod t m ++ (methodCallees st.source target m).map fun c =>
    (c.params.map (·.2)).drop (if c.receiver then 1 else 0)

/-- Whether the type `t` of the library, which an extension names `target`, has its own member `m`, and that takes the
arguments `args`, whose types are `types`. The other operand of an operator has the type of the first, or is a text as that is. -/
def ownTakes (st : State) (target : Name) (t : Ty) (m : Name) (args : List Expr) (types : List (Option Ty)) : Bool :=
  match ownForms st target t m with
  | [] => (libraryKind? t m <|> memberKind? st.out t m).isSome && (args.isEmpty || (operatorArity m).isSome && operand)
  | forms => operand && forms.any fun fs => (bindArgs fs (args.map takesArguments.keywordOf?)).isOk
where
  operand : Bool := match types with
    | [some u] => !["__iadd__", "__add__", "__eq__", "__ne__"].contains m || u == t || t == .string && (u matches .str _)
    | _ => true

/-- The constant `m` of the type that `p` names or of the value there, if an extension gives it: the first that the body
being read sees. Where it sees a method of that name before, the name stands for both. -/
def extendedConstant? (r : Reader) (sc : Scope) (p : Place) (m : Name) : M (Option Place) := do
  let st ← get
  if !st.source.constants.any (·.name.startsWith (m ++ st.source.mark ++ "l")) then return none
  let some (names, t, _) ← extendedAt r sc p | return none
  return names.findSome? fun target => (st.inSight st.source.extensions).findSome? fun e =>
    let g := libraryConstantName st.source.mark target m e.number
    if (st.libraryDecls target m).any (st.source.extensionOf ·.1 == some e.number) then some (.var (ambiguousName m)) else
    (st.source.constants.find? (·.name == g)).map fun c =>
      if c.sig.params.isEmpty then .var g else .index (.var g) (match typeArguments st target t with
        | [e] => e
        | es => indices es)

/-- The call of the member `m` of `p` with `brackets` and `args`, if an extension gives it. -/
def extendedCall? (r : Reader) (sc : Scope) (p : Place) (m : Name) (brackets args : List Expr) : M (Option Expr) := do
  let some (names, t, isStatic) ← extendedAt r sc p | return none
  let st ← get
  let found := names.map fun target => (target, st.libraryDecls target m)
  let some (target, decls) := found.find? (!·.2.isEmpty) | return none
  if let some c ← extendedConstant? r sc p m then if c != .var (ambiguousName m) then
    return some (← erroneous sc (.missingMethod .int "__call__"))
  let (decls, args, name) ← throughTrait st isStatic decls (libraryMemberName st.source.mark target m)
  let isMethod (key : Name) (fd : FunDecl) := !isStatic && !(st.source.decorators.lookup key).any (isStaticMember ·)
    && !fd.params.isEmpty
  let types ← argumentTypes sc args
  let fitting := decls.filter fun (key, fd) => takesArguments st key fd (if isMethod key fd then 1 else 0) args types
  let declared := st.textMethods t m
  let own := (libraryKind? t m <|> memberKind? st.out t m).isSome || !(ownForms st target t m).isEmpty || !declared.isEmpty
  if own && fitting.isEmpty then return none
  -- A struct that the library declares in Mojo says by the types of its parameters whether it takes them.
  let takes := if declared.isEmpty then ownTakes st target t m args types else declared.any (takesArguments st m · 1 args types)
  if own && takes then return some (← erroneous sc (.ambiguousCall m))
  let some (key, fd) := fitting.head? <|> decls.head? | return none
  let receiver := if isMethod key fd then [placeArgument p] else []
  let given := if t matches .struct "List" | .struct "Array" | .struct "SIMD" then [] else typeArguments st target t
  let own := st.bracketsOf key
  let given := given.filter fun e => (takesArguments.keywordOf? e).all fun x => own.any (·.name == x)
  let shadows := ((libraryParams.lookup target).getD []).filter fun (x, _) => own.any (·.name == x)
  if let some (x, _) := shadows.find? fun (x, bound) => own.any fun q => q.name == x &&
      q.bounds.any fun b => b != "AnyType" && !(bound.splitOn " & ").contains b then
    return some (← erroneous sc (.typeMismatch (.struct x) (.struct "AnyType")))
  let given := given ++ shadows.filterMap fun (x, _) =>
    ((valuesOf st target t).getD []).findSome? fun (y, v) => if x != y then none else match v with
      | .type u => some (keywordArg x (typeValue u))
      | .value e _ => some (keywordArg x e)
      | _ => none
  -- After the types of a pack only a name tells which parameter an argument in brackets is.
  let isOpenPack := (libraryParams.lookup target).any (·.any (·.1.startsWith "*"))
  let brackets := if !isOpenPack then brackets else
    (((st.bracketsOf key).drop 1).map (·.name)).zip brackets |>.map fun (x, e) =>
      if (takesArguments.keywordOf? e).isSome then e else keywordArg x e
  return some (bracketCall name (given ++ brackets) (receiver ++ args))
where
  isStaticMember (ds : List Decorator) : Bool := ds.any fun d => d.name == extensionDecorator && (d.args.getD []).length > 1
  /-- The member among `decls`, the functions `g`, that a call through a trait runs, the one that meets the requirement, the
  arguments by its names, with the default values of the trait, and the name of the function. -/
  throughTrait (st : State) (onType : Bool) (decls : List (Name × FunDecl)) (g : Name) : M (List (Name × FunDecl) × List Expr × Name) := do
    let all := (decls, args, g)
    if st.checking then return all
    let some asked := (requirementsFor st (boundTraits st s!"{st.current} {Print.placeText p}.{m}") m onType args (← argumentTypes sc args)).head? | return all
    let { trait := tr, req, key, .. } := asked
    let receiver := !(onType || asked.static)
    let meets := fun ((key, fd) : Name × FunDecl) => fd.params.length == req.params.length &&
      !asked.static != ((st.source.decorators.lookup key).any (isStaticMember ·)) &&
      (req.params.zip fd.params).all fun (r, q) => r.ty == .struct tr.name || r.ty == q.ty
    let met := decls.filter meets
    let some decl := met.find? (fun (key, _) => st.source.isWitness key) <|> met.head? | return all
    let own := if receiver then decl.2.params.drop 1 else decl.2.params
    let name := witnessName st.source.mark g ((overloadIndex decl.1).getD 0)
    let name := if st.source.funs.any (·.name == name) then name else g
    return ([decl], ← filledFrom r key req [] (own.map (·.name)) receiver args, name)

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

/-- The value of the type `t` that an initializer of an extension makes of the arguments `args`, if one takes them. The
type's own that takes any values gives way, but not that of a number for a literal
(`tests/sweep/extensions/README.md`). -/
def extendedInit? (sc : Scope) (t : Ty) (args : List Expr) : M (Option Expr) := do
  let st ← get
  let some target := (st.libraryTarget? t).filter st.extended.contains | return none
  if target == "SIMD" && args matches [.int _] | [.num _] then return none
  let types ← argumentTypes sc args
  let positional := args.all fun a => (takesArguments.keywordOf? a).isNone
  let fitting := (st.libraryDecls target "__init__").filter fun (key, fd) => takesArguments st key fd 0 args types &&
    !(positional && (types.zip (fd.params.filter (·.conv != .out))).any fun (u, p) => isOtherType u p.ty)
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
  | .call "$extendedmake" (e :: tv :: args) =>
    let .type t ← r.meaning sc .unknown tv | return e
    if let some made ← extendedInit? sc t args then return made
    -- With two initializers no single one is to blame for an element of another type.
    if let (some "Set", some ((_, .type u) :: _)) := (st.libraryTarget? t, valuesOf st "Set" t) then
      if (← args.mapM (typeOf sc ·)).any (isOtherType · u) then reject sc (.noMatchingInit t)
    return e
  | .listInit t args => return (← extendedInit? sc (.list t) args).getD e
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
    if let some t ← namedAt? r sc p then return (← extendedInit? sc t args).getD e
    match ← r.known sc p with
    | some .dynamic => return (← extendedCall? r sc p "__call__" [] args).getD e
    | _ => return e

end MojoGrimoire.Comptime
