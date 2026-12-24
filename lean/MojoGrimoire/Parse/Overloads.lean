import MojoGrimoire.Parse.VectorCalls
import MojoGrimoire.Parse.Slices
import MojoGrimoire.Parse.Compared
import MojoGrimoire.Parse.Declaration
import MojoGrimoire.Parse.Initializers
import MojoGrimoire.Parse.OptionalTypes
import MojoGrimoire.Check.Ref
import MojoGrimoire.Check.Operators
import MojoGrimoire.Check.Quick.Overloads
import MojoGrimoire.Check.StructResolution

/-!
Which repeated names are overloads the model supports, the internal names
of their declarations, and which declaration a call of such a name runs.

Two declarations of one name match, and are a redefinition the compiler
rejects, when their parameters, but `out` ones, match in order, in type
(`Self` as its struct) and in the kind of their convention: `imm` and
`mut` are one kind, `var` and `deinit` another, and `ref` a third
(`Declared.signature`), and their results do not tell them apart: a
result of a type not used by value, from an `out` parameter, tells its
declaration from one whose result, of such a type too, comes from a
`-> T`, or from an `out` parameter of another name (`Declared.distinct`). Any other
pair is an overload.

An overload set is supported when the compiler takes it and the model
covers its declarations: each is one that the compiler accepts alone
(`Declared.valid`), no two are a redefinition, and the name is no free
`main`, no struct's, no destructor's, no field's of the method's struct,
which no struct of the program declares twice, and no repeat of a
`@fieldwise_init` initializer. The model resolves the calls of a free
function written by its name, of a method written `p.m(…)` or `S.m(…)`,
and of an initializer written `S(…)` (`resolvedName`). The other overload sets stay outside the
subset (#417): those of `print`, `len` and `range`; those of a method
that the language calls by an operator, a subscript, a test, a call of a
value or a copy, whose name is a special name `__m__` or `copy`, but not
those that a `with` calls. A call that
fits two declarations equally well names `ambiguousName f`, which validation rejects as
`ambiguousCall`, as the compiler does (#761). -/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The result of the declaration `d` that tells it from another of its
name whose other parameters match: the type of its `out` parameter, but an
`out self`, with that parameter's name, or else the type of its result,
with no name; none when that type is `None` or a type used by value
(`MojoGrimoire.Check.byValueIn`), which no result tells apart. -/
def Declared.memResult (prog : Program) (d : Declared) : Option (Option Name × Ty) :=
  let (n, t) := match d.decl.params.find? (fun p => p.conv == .out && p.name != "self") with
    | some p => (some p.name, d.ty p.ty)
    | none => (none, d.ty d.decl.result)
  if t == .noneType || MojoGrimoire.Check.byValueIn prog t then none else some (n, t)

/-- Whether the compiler takes the declarations `a` and `b` of one name for
overloads: their parameters but the `out` ones differ (`signature`), or
both results are of types not used by value, under two names, one of
which may be a result's, which has none (`memResult`): `def f() -> T`
and `def f(out r: S)` are overloads. Two results of one name, or one of
a type used by value, or one result where the other has none, are a
redefinition. -/
def Declared.distinct (prog : Program) (a b : Declared) : Bool :=
  a.signature != b.signature ||
    match a.memResult prog, b.memResult prog with
    | some (n, _), some (m, _) => n != m
    | _, _ => false

/-- Whether each two of the declarations `ds` are distinct
(`Declared.distinct`). -/
def pairwiseDistinct (prog : Program) : List Declared → Bool
  | [] => true
  | d :: ds => ds.all (d.distinct prog ·) && pairwiseDistinct prog ds

/-- The struct of the program `prog` whose `__init__` the declaration `d`
is, when that struct is `@fieldwise_init` (#449). -/
def Declared.fieldwiseOf (prog : Program) (d : Declared) : Option StructDecl :=
  match d.owner with
  | some s =>
    if d.decl.name == "__init__" then
      (MojoGrimoire.Check.findStruct prog s).filter (·.fieldwiseInit)
    else none
  | none => none

/-- Whether the declaration `d`, an initializer of the `@fieldwise_init`
struct `sd`, repeats the synthesized one. Resolve `Self` in both the
fields and the parameters before comparing their types, since the subset
checks overloads on the raw declarations (`MojoGrimoire.Check.repeatsFieldwise`). -/
def Declared.repeatsFieldwise (sd : StructDecl) (d : Declared) : Bool :=
  MojoGrimoire.Check.repeatsFieldwise (StructDecl.withSelfFields sd)
    { d.decl with params := d.decl.params.map fun p => { p with ty := d.ty p.ty } }

/-- Whether the declarations `ds` of the name of `d`, in its scope, are
overloads that the compiler takes, in the program `prog`: each is valid
(`Declared.valid`), no two are a redefinition (`Declared.distinct`), none
repeats the
initializer that `@fieldwise_init` synthesizes, and the name is no free
`main`, no free operator reserved to methods (#1174), no struct's,
no destructor's and no field's of the method's struct, which no struct
of the program declares twice. -/
def overloads (prog : Program) (d : Declared) (ds : List Declared) : Bool :=
  let f := d.decl.name
  let clash := match d.owner with
    | none => f == "main" || f == "__init__" || f == "__deinit__" ||
      MojoGrimoire.Check.methodOnlyOperator f || (MojoGrimoire.Check.calleeStruct prog f).isSome
    | some s => f == "__deinit__" || f == "__del__" ||
      (prog.structs.filter (·.name == s)).length > 1 ||
      ((MojoGrimoire.Check.findStruct prog s).bind (MojoGrimoire.Check.fieldTy · f)).isSome
  let repeated := (d.fieldwiseOf prog).any fun sd => ds.any (·.repeatsFieldwise sd)
  !clash && !repeated && ds.all (·.valid prog) && pairwiseDistinct prog ds

/-- Whether the model resolves the calls of the overloaded name `f` in the
scope `owner`: a free function's, but `print`, `len` and `range`, which
name the standard library's too, and a method's, but one that the
language calls by an operator, a subscript, a test, a call of a value, a
construction or a copy, whose name is a special name `__m__` or `copy`. The
`__enter__` and `__exit__` that a `with` calls are resolved (#1821). -/
def resolvedName (owner : Option Name) (f : Name) : Bool :=
  match owner with
  | none => !["print", "len", "range"].contains f
  | some _ => ["__init__", "__enter__", "__exit__"].contains f || f != "copy" && !(f.startsWith "__" && f.endsWith "__")

/-- Whether the declarations `ds` of one name, in the scope `owner`, are an
overload set the model supports: the compiler takes it (`overloads`) and
the model resolves its calls (`resolvedName`). The markers of the `i`th
stand under its internal name (`Program.markers`). -/
def supportedOverloads (prog : Program) (owner : Option Name) (ds : List FunDecl) : Bool :=
  match ds with
  | [] => false
  | d :: _ =>
    let key := owner.elim d.name (· ++ "." ++ d.name)
    resolvedName owner d.name &&
      overloads prog ⟨owner, 0, d, false, {}⟩ (ds.zipIdx.map fun (fd, i) =>
        ⟨owner, 0, fd, false, (prog.markers.lookup (overloadName key i)).getD {}⟩)

/-- A supported overload set: its scope and the name the program wrote,
under which its declarations stand as `overloadName` names them. -/
structure OverloadGroup where
  owner : Option Name
  base : Name

/-- The set of the declarations `ds` of one scope and name, when they are
a supported overload set with more than one declaration. -/
def groupOf (prog : Program) (owner : Option Name) (base : Name) (ds : List FunDecl) :
    Option OverloadGroup :=
  if ds.length < 2 || !supportedOverloads prog owner ds then none else some ⟨owner, base⟩

/-- The supported overload sets of the program `prog`: each name of a free
function, and each name of a method of each struct, that the program
declares more than once and that is supported, in the order of the
program's declarations. -/
def overloadGroups (prog : Program) : List OverloadGroup :=
  let prog := prog.indexed
  let funNames := ((prog.funs.map (·.name)).filter (repeats prog)).eraseDups
  let funGroups := funNames.filterMap fun n =>
    groupOf prog none n (prog.funs.filter (·.name == n))
  let structGroups := prog.structs.flatMap fun sd =>
    let names := (sd.methods.map (·.name)).eraseDups
    names.filterMap fun n =>
      groupOf prog (some sd.name) n (sd.methods.filter (·.name == n))
  funGroups ++ structGroups

/-- The declarations `ds` of one scope, with the internal name of each
declaration of a supported overload set of `groups`, and unchanged
otherwise, in their order. -/
def renameDecls (groups : List OverloadGroup) (owner : Option Name) (ds : List FunDecl) : List FunDecl :=
  if !groups.any (·.owner == owner) then ds else
  let renamed (seen : List Name) (fd : FunDecl) : FunDecl :=
    let base := fd.name
    if groups.any (fun g => g.owner == owner && g.base == base) then
      { fd with name := overloadName base (seen.countP (· == base)) }
    else fd
  (ds.foldl (fun (acc : List FunDecl × List Name) fd => (acc.1 ++ [renamed acc.2 fd], fd.name :: acc.2))
    ([], [])).1

/-- The program `prog` with each declaration of a supported overload set
under its internal name (`overloadGroups`, `renameDecls`), and its other
declarations unchanged. The order of the declarations, and with it the
program's `order`, is the same. -/
def renameOverloads (prog : Program) : Program :=
  let groups := overloadGroups prog
  { prog with
    funs := renameDecls groups none prog.funs
    structs := prog.structs.map fun sd =>
      { sd with methods := renameDecls groups (some sd.name) sd.methods } }

/-- The declarations that a call of `f` chooses among, with the name that a
failed choice gives: those of a free function, or the initializers of a
struct. -/
def callCandidates (prog : Program) (f : Name) : Name × List Candidate :=
  match calleeStruct prog f with
  | none => (f, funCandidates prog f)
  | some sd =>
    let cands := initCandidates prog sd
    if cands.length < 2 && !sd.fields.any (·.1 == tagField) then (f, []) else (methodCallee f "__init__", cands)

/-- The elements of the argument `e` when it is a list literal with no type
of its own. -/
def untypedList : Expr → Option (List Expr)
  | .list .unknown es | .withDrops (.list .unknown es) _ _ _ => some es
  | _ => none

mutual
/-- Whether the type of each element of the literal `e`, at any depth, but
of a literal with no type of its own, is known (`TyEnv.leafTy`): an
element that has none, as one with an error has, is reported first. -/
def TyEnv.knownLeaves (prog : Program) (env : TyEnv) : Expr → Bool
  | .list .unknown es => env.knownLeavesAll prog es
  | .list _ _ => true
  | e => (env.leafTy prog e).isSome

/-- Whether each of the expressions `es` has `TyEnv.knownLeaves`. -/
def TyEnv.knownLeavesAll (prog : Program) (env : TyEnv) : List Expr → Bool
  | [] => true
  | e :: es => env.knownLeaves prog e && env.knownLeavesAll prog es
end

/-- Whether the expression `e` is a constant: an `Int` or a `Bool`
literal, or an operator but `and` and `or` on constants, which a `read`
parameter takes as it is (`MojoGrimoire.Check.ResArg`). -/
def constantArg : Expr → Bool
  | .int _ | .num _ | .bool _ => true
  | .unary _ a => constantArg a
  | .binary op a b => op != .and && op != .or && constantArg a && constantArg b
  | _ => false

/-- Whether the expression `e` is a call that returns a reference. -/
def TyEnv.refResult (prog : Program) (env : TyEnv) : Expr → Bool
  | .call f _ => (callSig prog f).toOption.any (·.origin.isSome)
  | .method p m args =>
    ((env.placeTy prog p).bind fun t => (methodSig prog t m args.length).toOption).any
      (·.origin.isSome)
  | _ => false

/-- Whether a loop with the binding `b` over the iterable `source`, of
type `t`, is one the model covers (#1594): `for var` and `for ref` over a
range, `for var` over a list, and `for ref` over a list the loop borrows,
a place or a reference result. -/
def TyEnv.coveredBinding (env : TyEnv) (prog : Program) (b : LoopBinding) (source : Expr)
    (t : Ty) : Bool :=
  b == .plain || (rangeType? t).isSome || t matches .list _ | .array .. | .listIter _ (.view _) &&
    (b == .var || isView t || source matches .place _ || env.refResult prog source)

/-- The receiver of `e` when it is a call of the getter of a struct that
declares a setter too: a subscript that a `mut` parameter takes as a place,
which the setter stores back (#1582). -/
def TyEnv.setterSubscript (prog : Program) (env : TyEnv) : Expr → Option Place
  | .call f [.place p, _] => match env.placeTy prog p with
    | some (.struct s) =>
      if f == methodCallee s "__getitem__" &&
        (declaredMethod prog (some (.struct s)) "__setitem__").isSome then some p else none
    | _ => none
  | _ => none

/-- The struct that the getter `fd` of a subscript gives, when it declares
the method `m`: the method is then called with the element as its receiver,
which a `mut` receiver passes as the getter's result, stored back or
returned by reference (#1582). -/
def elementMethod (prog : Program) (fd : FunDecl) (m : Name) : Option Name :=
  match fd.result with
  | .struct s => if (declaredMethod prog (some (.struct s)) m).isSome then some s else none
  | _ => none

/-- What a call knows of the argument `e`, of the type `t`: its type, the
form it is passed with, a place that may change being one of a variable
that may (`TyEnv.freePlace`), or an `Int` element of an `Int` of any
variable (`TyEnv.intElemPlace`), and a
call that returns a reference being a place, which may change when what
it points into may (`TyEnv.mutableAt`), and a subscript that a setter
stores back being a place, which may change when its receiver may
(`TyEnv.setterSubscript`); when it is a list literal with
no type of its own, the types it fits (`TyEnv.literalFit`; one it is not
known to fit, it does not); whether it is a constant (`constantArg`); and
the types that it converts to, those of optional values that hold it (#1332)
or of views of it (#1225), and those with an initializer that takes it
(#1753). -/
def TyEnv.resArg (prog : Program) (env : TyEnv) (e : Expr) (t : Option Ty) : ResArg :=
  let form : ArgForm := match e with
    | .place p => .place (env.freePlace prog p || env.intElemPlace prog p)
    | .transfer _ => .transfer
    | e => if env.refResult prog e then .place (env.mutableAt prog e) else
      match env.setterSubscript prog e with
      | some p => .place (env.freePlace prog p)
      | none => .value
  let litFit := (untypedList e).map fun es u =>
    env.literalFit prog u (.list .unknown es) == some true
  let wraps := fun u => t.any (viewable · u) ||
    (heldTy? prog u).any fun held => t == some .noneType || materialized e t == some held
  let initializes := fun u => t.any fun t => (implicitInit? prog t u).isSome || fillsVector (some t) (literalNumTy? e).isSome u
  ⟨t, form, litFit, constantArg e, (literalNumTy? e).isSome, wraps, initializes, false⟩

/-- Each inferred argument and how to reuse it for a parameter. Retype
a literal for the selected type. Reuse an inferred index, unless a
`mut` or `ref` parameter needs the original place instead of a getter;
passed `mut`, a subscript of a struct that declares `__getitem__` stays a
call of its getter, as with one declaration (`inferArg`, #1582).
Keep the inferred expressions even for excess arguments (#1405). -/
def TyEnv.reusedArgs (prog : Program) (env : TyEnv) (args : List Expr)
    (typed : List (Expr × Option Ty)) : List (Expr × (Param → Option Expr)) :=
  List.zipWith (fun a (e, t) => (e, fun prm => match a, e with
    | .list .unknown _, .list .unknown _ =>
      some (literalArg prm (env.retype prog prm.ty e).1)
    | .place (.index _ i), .call _ [.place p, j] =>
      if !prm.keepsPlace then some e
      else if prm.conv == .mutable &&
        (declaredMethod prog (env.placeTy prog p) "__getitem__").isSome then some e
      else if i matches .list .. | .withDrops .. | .temp .. then none
      else some (.place (.index p j))
    | .list .., _ | .withDrops .., _ | .temp .., _ => none
    | _, _ =>
      let held := (heldTy? prog prm.ty).bind fun u => wrapped prm.ty u (e, t)
      let r := held <|> converted? prog prm.ty (e, t)
      some ((r.getD (given prm.ty (e, t))).1))) args typed

/-- The name of the one candidate for a method of a vector that is an operation
on it. -/
def vectorMark : Name := "$vector"

/-- The declarations that a call of the method `m` of a value of the type `t`
may be of (`methodCandidates`), or the mark of an operation on vectors
(`vectorMark`). -/
def valueCandidates (prog : Program) (t : Ty) (m : Name) : List Candidate :=
  if (isVectorMethod m && t.vector?.isSome) || ((takesLanes m || helperMethods.contains m) && isPointer t) then [⟨vectorMark, ⟨m, [], t, [], none, false⟩⟩]
  else methodCandidates prog t m

/-- The operation on vectors that the method `m` is on the first of `args`,
its receiver, with the others (`vectorMethod`). -/
def vectorMethodCall (prog : Program) (m : Name) : List (Expr × Option Ty) → Option (Expr × Option Ty)
  | (.place (.deref _ a), t) :: rest => pointerLanes m (a, t) rest <|> pointerHelper prog m (.place (.deref "$refPointer" a), t) rest <|> vectorMethod m (a, t) rest
  | self :: rest => pointerLanes m self rest <|> pointerHelper prog m self rest <|> vectorMethod m self rest
  | [] => none

/-- The call of the overloaded name `f` among the declarations `cands`,
with the typed arguments `args`, a method's receiver first: the call of
the declaration that fits best (`pickOverload`), by its internal name,
with the arguments that `argsFor` infers for its parameters, and the
call's result; or the call of `noMatchName f` or `ambiguousName f` when
none fits or two fit equally well. `build` makes the call of a name.
None when `f` is not overloaded, or when an argument has no type, as an
argument with an error has, which the call then reports first: a list
literal with no type of its own counts by its elements
(`TyEnv.knownLeaves`), so that `[]` and `[[], [1]]` are chosen for. -/
def TyEnv.overloadCall (prog : Program) (env : TyEnv) (cands : List Candidate) (f : Name)
    (args : Thunk (List (Expr × Option Ty))) (method : Bool)
    (argsFor : List Param → List Expr) (build : Name → List Expr → Expr) :
    Option (Expr × Option Ty) :=
  if let some r := if cands.any (·.name == vectorMark) then vectorMethodCall prog f args.get else none then some r else
  if cands.length < 2 || args.get.any (fun (e, t) =>
      match untypedList e with
      | some es => !env.knownLeavesAll prog es
      | none => t.isNone) then none else
    let rest := if method then args.get.tail else args.get
    match pickOverload prog (args.get.map fun (e, t) => env.resArg prog e t) cands with
    | .one c =>
      let sig := funSig c.fd method
      some (build c.name (argsFor sig.params), some sig.result)
    | .noneFit => some (build (noMatchName f) (rest.map (·.1)), none)
    | .ambiguous => some (build (ambiguousName f) (rest.map (·.1)), none)

/-- The call of the method `m` of the struct `s` with the receiver `recv`
and arguments inferred as `typed`, and by `argsFor` for the parameters
after the receiver: the call of the overload that fits best, or of its one
declaration. -/
def TyEnv.elementCall (prog : Program) (env : TyEnv) (s m : Name) (recv : Expr)
    (typed : Thunk (List (Expr × Option Ty)))
    (argsFor : List Param → List Expr) : Expr × Option Ty :=
  let build := fun n as => Expr.call (methodCallee s n) (recv :: as)
  match env.overloadCall prog (valueCandidates prog (.struct s) m) m
      (Thunk.mk fun _ => (recv, some (.struct s)) :: typed.get) true
      (fun ps => argsFor ps) build with
  | some r => r
  | none =>
    let sig := (declaredMethod prog (some (.struct s)) m).map fun (_, fd) => funSig fd true
    (build m (argsFor (sig.elim [] (·.params))), sig.map (·.result))

end MojoGrimoire.Parse
