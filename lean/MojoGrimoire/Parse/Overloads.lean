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
that the language calls by a subscript, a test, a call of a
value or a copy, whose name is a special name `__m__` or `copy`, but not
`__hash__` and those that a binary operator (#2047) or a `with` calls. A call that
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
redefinition. The default of a trait is none of the struct's method beside it. -/
def Declared.distinct (prog : Program) (a b : Declared) : Bool :=
  a.signature != b.signature || a.markers.supplied != b.markers.supplied ||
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
scope `owner`: a free function's, whatever name of the library it hides (#417),
and a method's, but one that the
language calls by a test, a conversion or a copy, whose name is a special name
`__m__` or `copy`. The `__enter__` and `__exit__` that a `with` calls are
resolved (#1821), and so are the methods of the binary operators, of a call of
a value, of a subscript, of an attribute and of a loop (#2047), `__round__` and `__hash__`. -/
def resolvedName (owner : Option Name) (f : Name) : Bool :=
  match owner with
  | none => true
  | some _ => ["__init__", "__enter__", "__exit__", "__hash__", "__pow__", "__ipow__", "__is__", "__isnot__",
      "__call__", "__round__", "__getitem__", "__setitem__", "__getattr__", "__setattr__", "__iter__", "__next__"].contains f ||
    inferredOperatorArity f == some 2 || f != "copy" && !(f.startsWith "__" && f.endsWith "__")

/-- Whether the declarations `ds` of one name, in the scope `owner`, are an
overload set the model supports: the compiler takes it (`overloads`) and
the model resolves its calls (`resolvedName`). The markers of the `i`th
stand under its internal name (`Program.markers`), and `statics` has it when it
is static. -/
def supportedOverloads (prog : Program) (owner : Option Name) (ds : List FunDecl) (statics : List Name) : Bool :=
  match ds with
  | [] => false
  | d :: _ =>
    let key := owner.elim d.name (· ++ "." ++ d.name)
    resolvedName owner d.name &&
      overloads prog { owner, line := 0, decl := d, raises := false } (ds.zipIdx.map fun (fd, i) =>
        { owner, line := 0, decl := fd, raises := false, static := statics.contains (overloadName d.name i)
          markers := (prog.markers.lookup (overloadName key i)).getD {} })

/-- A supported overload set: its scope and the name the program wrote,
under which its declarations stand as `overloadName` names them. -/
structure OverloadGroup where
  owner : Option Name
  base : Name

/-- The set of the declarations `ds` of one scope and name, when they are
a supported overload set with more than one declaration. -/
def groupOf (prog : Program) (owner : Option Name) (base : Name) (ds : List FunDecl)
    (statics : List Name := []) : Option OverloadGroup :=
  if ds.length < 2 || !supportedOverloads prog owner ds statics then none else some ⟨owner, base⟩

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
      groupOf prog (some sd.name) n (sd.methods.filter (·.name == n)) sd.statics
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
struct. A name that already says which initializer it is chooses among none. -/
def callCandidates (prog : Program) (f : Name) : Name × List Candidate :=
  match calleeStruct prog f with
  | none => (f, funCandidates prog f)
  | some sd =>
    if (overloadIndex f).isSome then (f, []) else
    let cands := initCandidates prog sd
    if cands.length < 2 && !sd.fields.any (·.1 == tagField) then (f, []) else (methodCallee f "__init__", cands)

end MojoGrimoire.Parse
