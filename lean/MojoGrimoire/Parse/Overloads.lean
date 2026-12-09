import MojoGrimoire.Parse.Compared
import MojoGrimoire.Check.Ref
import MojoGrimoire.Check.Resolve
import MojoGrimoire.Check.Operators
import MojoGrimoire.Check.Overloads

/-!
Which repeated names are overloads the model supports, the internal names
of their declarations, and which declaration a call of such a name runs.

Two declarations of one name match, and are a redefinition the compiler
rejects, when their parameters, but `out` ones, match in order, in type
(`Self` as its struct) and in the kind of their convention: `imm` and
`mut` are one kind, `var` and `deinit` another, and `ref` a third
(`Declared.signature`), and their results do not tell them apart: a
result of a type not used by value, from an `out` parameter, tells its
declaration from one whose result of that type comes from a `-> T`, or
from an `out` parameter of another name (`Declared.distinct`). Any other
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
`copy`, initializers included; and those with a call that fits two declarations
equally well (`ambiguousOverloads`), which the compiler rejects as
ambiguous. -/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The type `t` in the declaration `d`, with `Self` replaced by its struct
for a method. -/
def Declared.ty (d : Declared) (t : Ty) : Ty :=
  (d.owner.map (Ty.withSelf · t)).getD t

/-- What tells the declaration `d` from another of its name: the type, with
`Self` replaced by its struct, and the kind of convention of each of its
parameters but the `out` ones. -/
def Declared.signature (d : Declared) : List (Ty × Conv) :=
  (d.decl.params.filter (·.conv != .out)).map fun p => (d.ty p.ty, overloadKind p.conv)

/-- The result of the declaration `d` that tells it from another of its
name whose other parameters match: the type of its `out` parameter, but an
`out self`, with that parameter's name, or else the type of its result,
with no name; none when that type is `None` or a type used by value
(`MojoGrimoire.Check.byValueIn`), whose results compare by type alone. -/
def Declared.memResult (prog : Program) (d : Declared) : Option (Option Name × Ty) :=
  let (n, t) := match d.decl.params.find? (fun p => p.conv == .out && p.name != "self") with
    | some p => (some p.name, d.ty p.ty)
    | none => (none, d.ty d.decl.result)
  if t == .noneType || MojoGrimoire.Check.byValueIn prog t then none else some (n, t)

/-- Whether the compiler takes the declarations `a` and `b` of one name for
overloads: their parameters but the `out` ones differ (`signature`), or
their results are of one type that is not used by value, one from an
`out` parameter and the other from a result, or from `out` parameters of
two names (`memResult`). Two results of other types, or of a type used
by value, or one result where the other has none, are a redefinition. -/
def Declared.distinct (prog : Program) (a b : Declared) : Bool :=
  a.signature != b.signature ||
    match a.memResult prog, b.memResult prog with
    | some (n, t), some (m, u) => t == u && n != m
    | _, _ => false

/-- Whether each two of the declarations `ds` are distinct
(`Declared.distinct`). -/
def pairwiseDistinct (prog : Program) : List Declared → Bool
  | [] => true
  | d :: ds => ds.all (d.distinct prog ·) && pairwiseDistinct prog ds

/-- Whether the declarations `a` and `b` are of one name in one scope. -/
def Declared.sameName (a b : Declared) : Bool :=
  a.owner == b.owner && a.decl.name == b.decl.name

/-- Whether the first parameter of the declaration `d` is the `self` that
the compiler requires of a method of its struct: `out self` for
`__init__`; for any other method a `self` of another convention, or an
`out self` that returns nothing and is followed by a parameter of the
struct's type, which the compiler takes for its self argument. A free
function has none to check. -/
def Declared.selfValid (d : Declared) : Bool :=
  match d.owner, d.decl.params.head? with
  | none, _ => true
  | some _, none => false
  | some s, some p =>
    p.name == "self" && d.ty p.ty == .struct s &&
      (if d.decl.name == "__init__" then p.conv == .out
       else p.conv != .out ||
         (d.decl.result == .noneType &&
           (d.decl.params.tail.head?.any fun q => d.ty q.ty == .struct s) == true))

/-- Whether the compiler takes the declaration `d` of the program `prog`
alone, before it compares it with another of its name: its parameters have
distinct names; its parameters and its result have types of the program
(`MojoGrimoire.Check.validTy`), which `Self` outside a struct, `List[None]`
and a function are not; it has one `out` parameter at most, and none with
a result; a `deinit` parameter only as a method, of its struct's type; a later
`out self` only in `__init__`; a method's `self` (`selfValid`); an origin
that names parameters passed as locations (`MojoGrimoire.Check.checkOrigin`);
and an operator method's number of operands
(`MojoGrimoire.Check.operatorMisfit`). Where the checker is stricter than
the compiler here, the name keeps the checker's error, never exit 3. -/
def Declared.valid (prog : Program) (d : Declared) : Bool :=
  let ps := d.decl.params
  let r := d.decl.result
  decide (ps.map (·.name)).Nodup &&
    ps.all (MojoGrimoire.Check.validTy prog <| d.ty ·.ty) &&
    (r == .noneType || MojoGrimoire.Check.validTy prog (d.ty r)) &&
    ps.countP (·.conv == .out) ≤ 1 &&
    (r == .noneType || !ps.any (·.conv == .out)) &&
    ps.all (fun p => p.conv != .deinit || d.owner.any (d.ty p.ty == .struct ·)) &&
    (d.decl.name == "__init__" || !ps.tail.any fun p => p.conv == .out && p.name == "self") &&
    d.selfValid &&
    (MojoGrimoire.Check.checkOrigin prog d.decl (Thunk.pure false) matches .ok _) &&
    (d.owner.isNone || (MojoGrimoire.Check.operatorMisfit d.decl).isNone)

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
struct `sd`, repeats the synthesized one, with `Self` replaced by its
struct (`MojoGrimoire.Check.repeatsFieldwise`). -/
def Declared.repeatsFieldwise (sd : StructDecl) (d : Declared) : Bool :=
  MojoGrimoire.Check.repeatsFieldwise sd
    { d.decl with params := d.decl.params.map fun p => { p with ty := d.ty p.ty } }

/-- Whether the declarations `ds` of the name of `d`, in its scope, are
overloads that the compiler takes, in the program `prog`: each is valid
(`Declared.valid`), no two are a redefinition (`Declared.distinct`), none
repeats the
initializer that `@fieldwise_init` synthesizes, and the name is no free
`main`, no struct's, no destructor's and no field's of the method's struct,
which no struct of the program declares twice. -/
def overloads (prog : Program) (d : Declared) (ds : List Declared) : Bool :=
  let f := d.decl.name
  let clash := match d.owner with
    | none => f == "main" || f == "__init__" || f == "__deinit__" ||
      (MojoGrimoire.Check.findStruct prog f).isSome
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
      overloads prog ⟨owner, 0, d⟩ (ds.map fun fd => ⟨owner, 0, fd⟩)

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

mutual
/-- Whether the expression `e` is a list literal with no type of its own
whose elements are such literals too, all empty at the bottom, as `[]`
and `[[], []]` are: a literal that has no type and no error. -/
def emptyLiteral : Expr → Bool
  | .list .unknown es => emptyLiterals es
  | _ => false

/-- Whether each of the expressions `es` is an `emptyLiteral`. -/
def emptyLiterals : List Expr → Bool
  | [] => true
  | e :: es => emptyLiteral e && emptyLiterals es
end

/-- What a call knows of the argument `e`, of the type `t`: its type, the
form it is passed with, a call that returns a reference into what may
change being a place that may, and, when it is a list literal with no type
of its own, the types it fits (`TyEnv.literalFit`; one it is not known to
fit, it does not). -/
def TyEnv.resArg (prog : Program) (env : TyEnv) (e : Expr) (t : Option Ty) : ResArg :=
  let form : ArgForm := match e with
    | .place p => .place (env.mutableAt prog (.place p))
    | .transfer _ => .transfer
    | e => if env.mutableAt prog e then .place true else .value
  let litFit := match e with
    | .list .unknown es | .withDrops (.list .unknown es) _ _ _ =>
      some fun u => env.literalFit prog false u (.list .unknown es) == some true
    | _ => none
  ⟨t, form, litFit⟩

/-- Of the arguments `args` of a call, with `typed` what inference gave
each with no type expected, the ones that need no inferring again for a
parameter: a call or a method call, whose inference expects nothing, so
that a call nested in the arguments of overloaded calls is inferred once. -/
def reusedArgs (args : List Expr) (typed : List (Expr × Option Ty)) : List (Option Expr) :=
  List.zipWith (fun a (e, _) => if a matches .call .. | .method .. then some e else none) args typed

/-- The call of the overloaded name `f` among the declarations `cands`,
with the typed arguments `args`, a method's receiver first: the call of
the declaration that fits best (`pickOverload`), by its internal name,
with the arguments that `argsFor` infers for its parameters, and the
call's result; or the call of `noMatchName f` or `ambiguousName f` when
none fits or two fit equally well. `build` makes the call of a name.
None when `f` is not overloaded, or when an argument has no type, as an
argument with an error has, which the call then reports first; a list
literal that has no type and no error (`emptyLiteral`) is chosen for. -/
def TyEnv.overloadCall (prog : Program) (env : TyEnv) (cands : List Candidate) (f : Name)
    (args : Thunk (List (Expr × Option Ty))) (method : Bool)
    (argsFor : List Param → List Expr) (build : Name → List Expr → Expr) :
    Option (Expr × Option Ty) :=
  if cands.length < 2 || args.get.any (fun (e, t) => t.isNone && !emptyLiteral e) then none else
    let rest := if method then args.get.tail else args.get
    match pickOverload prog (args.get.map fun (e, t) => env.resArg prog e t) cands with
    | .one c =>
      let sig := funSig c.fd method
      some (build c.name (argsFor sig.params), some sig.result)
    | .noneFit => some (build (noMatchName f) (rest.map (·.1)), none)
    | .ambiguous => some (build (ambiguousName f) (rest.map (·.1)), none)

/-- The overloaded names of the program `prog` that a call names
ambiguously (`ambiguousName`), without the struct of a callee
`S.m`. -/
def ambiguousOverloads (prog : Program) : List Name :=
  let bodies := prog.funs.flatMap (·.body) ++ prog.structs.flatMap fun sd =>
    (sd.init.toList ++ sd.methods).flatMap (·.body) ++ sd.deinit.getD []
  (MojoGrimoire.Check.stmtsNames bodies).filterMap fun n =>
    if isAmbiguousName n then
      let f := markedBaseName n
      some ((calleeMethod f).elim f (·.2.1))
    else none

end MojoGrimoire.Parse
