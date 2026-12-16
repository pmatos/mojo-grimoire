import MojoGrimoire.Parse.Slices
import MojoGrimoire.Parse.Compared
import MojoGrimoire.Parse.Declaration
import MojoGrimoire.Check.Ref
import MojoGrimoire.Check.Operators
import MojoGrimoire.Check.Overloads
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
function written by its name, and of a method written `p.m(…)` or
`S.m(…)` (`resolvedName`). The other overload sets stay outside the
subset (#417): those of `print`, `len` and `range`; those of a method
that the language calls by an operator, a subscript, a test, a call of a
value, a construction or a copy, whose name is a special name `__m__` or
`copy`, including multiple written initializers. A call that fits two declarations equally
well names `ambiguousName f`, which validation rejects as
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
      MojoGrimoire.Check.methodOnlyOperator f || (MojoGrimoire.Check.findStruct prog f).isSome
    | some s => f == "__deinit__" || f == "__del__" ||
      (prog.structs.filter (·.name == s)).length > 1 ||
      ((MojoGrimoire.Check.findStruct prog s).bind (MojoGrimoire.Check.fieldTy · f)).isSome
  let repeated := (d.fieldwiseOf prog).any fun sd => ds.any (·.repeatsFieldwise sd)
  !clash && !repeated && ds.all (·.valid prog) && pairwiseDistinct prog ds

/-- Whether the model resolves the calls of the overloaded name `f` in the
scope `owner`: a free function's, but `print`, `len` and `range`, which
name the standard library's too, and a method's, but one that the
language calls by an operator, a subscript, a test, a call of a value, a
construction or a copy, whose name is a special name `__m__` or `copy`. -/
def resolvedName (owner : Option Name) (f : Name) : Bool :=
  match owner with
  | none => !["print", "len", "range"].contains f
  | some _ => f != "copy" && !(f.startsWith "__" && f.endsWith "__")

/-- Whether the declarations `ds` of one name, in the scope `owner`, are an
overload set the model supports: the compiler takes it (`overloads`) and
the model resolves its calls (`resolvedName`). -/
def supportedOverloads (prog : Program) (owner : Option Name) (ds : List FunDecl) : Bool :=
  match ds with
  | [] => false
  | d :: _ =>
    resolvedName owner d.name &&
      overloads prog ⟨owner, 0, d, false⟩ (ds.map fun fd => ⟨owner, 0, fd, false⟩)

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
  let funNames := (prog.funs.map (·.name)).eraseDups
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

/-- A construction with one explicit initializer and one synthesized by
`@fieldwise_init` chooses between them like a free call (#1405). Both
give the struct. Rank fields passed by value as `imm`, the rest as `var`.
The explicit initializer keeps the bare name, the synthesized one takes
the next overload name. A failed choice names the initializer. -/
def callCandidates (prog : Program) (f : Name) : Name × List Candidate :=
  match findStruct prog f with
  | none => (f, funCandidates prog f)
  | some sd => match sd.init with
    | some fd =>
      if !sd.replacedInits.isEmpty || !synthesizesFieldwise sd then (f, []) else
        let ps := sd.fields.map fun (x, t) =>
          Param.mk (if byValueIn prog t then .read else .owned) x t
        let name := overloadName f 1
        (methodCallee f "__init__",
          [⟨f, { fd with params := fd.params.tail, result := .struct f }⟩,
           ⟨name, ⟨name, ps, .struct f, [], none, false⟩⟩])
    | none => (f, [])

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
  | .int _ | .bool _ => true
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

/-- What a call knows of the argument `e`, of the type `t`: its type, the
form it is passed with, a place that may change being one of a variable
that may (`TyEnv.freePlace`), or an `Int` element of an `Int` of any
variable (`TyEnv.intElemPlace`), and a
call that returns a reference being a place, which may change when what
it points into may (`TyEnv.mutableAt`); when it is a list literal with
no type of its own, the types it fits (`TyEnv.literalFit`; one it is not
known to fit, it does not); and whether it is a constant
(`constantArg`). -/
def TyEnv.resArg (prog : Program) (env : TyEnv) (e : Expr) (t : Option Ty) : ResArg :=
  let form : ArgForm := match e with
    | .place p => .place (env.freePlace prog p || env.intElemPlace prog p)
    | .transfer _ => .transfer
    | e => if env.refResult prog e then .place (env.mutableAt prog e) else .value
  let litFit := (untypedList e).map fun es u =>
    env.literalFit prog u (.list .unknown es) == some true
  ⟨t, form, litFit, constantArg e⟩

/-- Each inferred argument and how to reuse it for a parameter. Retype
a literal for the selected type. Reuse an inferred index, unless a
`mut` or `ref` parameter needs the original place instead of a getter.
Keep the inferred expressions even for excess arguments (#1405). -/
def TyEnv.reusedArgs (prog : Program) (env : TyEnv) (args : List Expr)
    (typed : List (Expr × Option Ty)) : List (Expr × (Param → Option Expr)) :=
  List.zipWith (fun a (e, _) => (e, fun prm => match a, e with
    | .list .unknown _, .list .unknown _ =>
      some (literalArg prm (env.retype prog prm.ty e).1)
    | .place (.index _ i), .call _ [.place p, j] =>
      if prm.conv != .mutable && prm.conv != .ref then some e
      else if i matches .list .. | .withDrops .. | .temp .. then none
      else some (.place (.index p j))
    | .list .., _ | .withDrops .., _ | .temp .., _ => none
    | _, _ => some e)) args typed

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

/-- An index whose bounds the program checks only at run time. A
constant selected by `defer` stands as the one element of an `Int`
literal, so it remains a subscript with the same element reference.
An array's named getter defers every constant (#912). A list's
`unsafe_get` defers only negative constants (#998). -/
def runtimeIndex (i : Expr) (defer : Int → Bool := fun _ => true) : Expr :=
  if (constInt i).any defer then .list .int [i] else i

/-- The index `i` with any literal of one `Int` around it taken off: Mojo
makes a literal `[e]` passed where an `Int` is expected the `Int` `e`. -/
def unwrapIntLiteral : Expr → Expr
  | .list .int [a] => unwrapIntLiteral a
  | e => e

/-- The call `p.m(raw)` on a value of type `pt`, whose result has the type
`res`, with its arguments inferred against its signature (`args`), or with
no type expected (`typed`), where the names of `env` are in scope. The
subscript `p[i]` is a call `p.__getitem__(i)` of a list's getter with one
argument, so it is checked and run as the subscript (#427). A list's
`p.unsafe_get(i)` is that subscript too, a reference to the element, when
its index, once a literal of one `Int` around it is taken off
(`unwrapIntLiteral`), is an `Int`. For a constant below zero the
ordinary subscript would report `negativeIndex`, so its bounds are
checked only at run time (`runtimeIndex`, #910, #998). On an
array, the getter, whose index an `Int` must be, is the subscript of its
index read at run time (`runtimeIndex`, #912). An array's `unsafe_get`,
named `arrayGetName`, stays a call, whose index the compiler passes by reference
(`MojoGrimoire.Check.arrayMethod`), with its arguments inferred with no
type expected, as its parameter takes any `Indexer`, which no list
literal converts to. The same holds for `concat` and `extend` except for a list literal,
which its parameter types. Any other call stays as it is. Each call infers
its arguments once, so nested calls take time linear in their depth. -/
def listSubscript (prog : Program) (env : TyEnv) (typed : Thunk (List (Expr × Option Ty)))
    (pt : Option Ty) (p : Place) (m : Name) (res : Option Ty) (raw : List Expr)
    (args : Thunk (List Expr)) : Expr × Option Ty :=
  let call := fun (as : List Expr) => (Expr.method p m as, res)
  match pt, m, concatLength m with
  | some (.list _), "__getitem__", _ | some (.array ..), "__getitem__", _ => match args.get with
    | [i] => (.place (.index p (if pt matches some (.array ..) then runtimeIndex i else i)), res)
    | as => call as
  | some (.list _), "unsafe_get", _ => match args.get with
    | [i] =>
      let k := unwrapIntLiteral i
      if env.leafTy prog k == some .int then
        (.place (.index p (runtimeIndex k (fun n => wrap n < 0))), res)
      else call [i]
    | as => call as
  | some (.array ..), _, some _ => match raw with
    | [.list ..] => call args.get
    | _ => call (typed.get.map (·.1))
  | some (.list _), _, _ =>
    if listMethodName m == "extend" && !(raw matches [.list ..]) then call (typed.get.map (·.1))
    else
      let es := if (sliced m).isSome then args.get else literalsInTurn prog (env.refResult prog) raw args.get
      if m == "index" then (env.indexCall prog p es, res) else call es
  | _, _, _ => if genericIndexArg pt m then call (typed.get.map (·.1)) else call args.get

/-- The name of the method `m` called on a value of type `pt` with the
arguments `args`, inferred as `typed`: a call of an array's `concat` whose
argument is an array of `j` elements, or a list literal of `j` elements,
whose type inference may not tell with no type expected, is named with `j`
(`concatName`), as the signature of the call depends on it, and a call of
an array's `unsafe_get` is named `arrayGetName`, as it gives a reference
where a list's `unsafe_get` that stays a call gives a copy (#912). A call of `extend` with an array
records its length for the span parameter. An `Int` on a list of `Int`s
selects the scalar overload. A literal takes the list parameter's type
and other calls use that signature to diagnose misfits (#907). A slice records which parts have type `None`
(`sliceName`, #1225). -/
def sequenceMethodName (pt : Option Ty) (m : Name) (args : List Expr)
    (typed : Thunk (List (Expr × Option Ty))) : Name :=
  match pt, m, args with
  | some (.list _), "extend", [.list ..] => m
  | some (.list t), "extend", [_] => match typed.get with
    | [(_, some (.array _ j))] => s!"extend${j}"
    | [(_, some .int)] => if t == .int then "extend$int" else m
    | _ => m
  | some (.array ..), "concat", [.list _ es] => concatName es.length
  | some (.array ..), "concat", [_] => match typed.get with
    | [(_, some (.array _ j))] => concatName j
    | _ => m
  | some (.array ..), "unsafe_get", _ => arrayGetName
  | _, _, _ => sliceName m (Thunk.mk fun _ => typed.get.map (·.2))

end MojoGrimoire.Parse
