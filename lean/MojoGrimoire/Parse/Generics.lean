import MojoGrimoire.Parse.TraitDefaults
import MojoGrimoire.Check.Generics
import MojoGrimoire.Parse.VectorTypes

/-!
The archetypes and instances of generic functions (#1333).

Each type parameter of a generic function stands, in the function's
declaration, for its archetype (`MojoGrimoire.Check.archetypeName`): a
declaration with no fields, which conforms to the parameter's bounds
and has every method they require, inherit or default, as a requirement, `Self` standing for the archetype. The
operators that `Equatable` and `Comparable` promise are methods of it
too. Its values copy as they say: implicitly under
`ImplicitlyCopyable`, by `.copy()` under `Copyable`, and not at all
otherwise. The archetypes stand just before their function, so that the
bounds are checked there, and the function is checked once with them.

An instance of a generic function, named by its type arguments
(`MojoGrimoire.Core.instanceName`), is the function's declaration with
each archetype replaced by its type argument, in the types and in the
calls it holds. A call of a method there keeps the archetype's names (`markVia`).
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

mutual
/-- The place `p` with `ty` applied to the types and `ex` to the
expressions it holds, inner ones first. -/
def Place.mapIn (ty : Ty → Ty) (ex : Expr → Expr) : Place → Place
  | .var x => .var x
  | .field p f => .field (Place.mapIn ty ex p) f
  | .index p i => .index (Place.mapIn ty ex p) (Expr.mapIn ty ex i)
  | .transferred p => .transferred (Place.mapIn ty ex p)
  | .deref x e => .deref x (Expr.mapIn ty ex e)

/-- The expression `e` with `ty` applied to its types and `ex` to it and
the expressions it holds, inner ones first. -/
def Expr.mapIn (ty : Ty → Ty) (ex : Expr → Expr) : Expr → Expr
  | .place p => ex (.place (Place.mapIn ty ex p))
  | .transfer p => ex (.transfer (Place.mapIn ty ex p))
  | .copy p => ex (.copy (Place.mapIn ty ex p))
  | .call f args => ex (.call f (Expr.listMapIn ty ex args))
  | .method p m args => ex (.method (Place.mapIn ty ex p) m (Expr.listMapIn ty ex args))
  | .unary op x => ex (.unary op (Expr.mapIn ty ex x))
  | .binary op x y => ex (.binary op (Expr.mapIn ty ex x) (Expr.mapIn ty ex y))
  | .list u es => ex (.list (ty u) (Expr.listMapIn ty ex es))
  | .listInit u es => ex (.listInit (ty u) (Expr.listMapIn ty ex es))
  | .callValue t c args => ex (.callValue (ty t) (Expr.mapIn ty ex c) (Expr.listMapIn ty ex args))
  | .withDrops x pre early post =>
    ex (.withDrops (Expr.mapIn ty ex x) (pre.map (Place.mapIn ty ex))
      (early.map (Place.mapIn ty ex)) (post.map (Place.mapIn ty ex)))
  | .temp x v => ex (.temp x (Expr.mapIn ty ex v))
  | e => ex e

/-- The expressions `es`, each mapped (`Expr.mapIn`). -/
def Expr.listMapIn (ty : Ty → Ty) (ex : Expr → Expr) : List Expr → List Expr
  | [] => []
  | e :: es => Expr.mapIn ty ex e :: Expr.listMapIn ty ex es
end

mutual
/-- The statement `st` with `ty` applied to its types and `ex` to its
expressions (`Expr.mapIn`). -/
def Stmt.mapIn (ty : Ty → Ty) (ex : Expr → Expr) : Stmt → Stmt
  | .decl x t init => .decl x (ty t) (init.map (Expr.mapIn ty ex))
  | .refDecl x e => .refDecl x (Expr.mapIn ty ex e)
  | .assign p e => .assign (Place.mapIn ty ex p) (Expr.mapIn ty ex e)
  | .expr e => .expr (Expr.mapIn ty ex e)
  | .discard e => .discard (Expr.mapIn ty ex e)
  | .print args => .print (Expr.listMapIn ty ex args)
  | .ifElse c x y => .ifElse (Expr.mapIn ty ex c) (Stmt.blockMapIn ty ex x) (Stmt.blockMapIn ty ex y)
  | .whileLoop c body => .whileLoop (Expr.mapIn ty ex c) (Stmt.blockMapIn ty ex body)
  | .ret value => .ret (value.map (Expr.mapIn ty ex))
  | .drop p => .drop (Place.mapIn ty ex p)
  | .dropIfPresent p => .dropIfPresent (Place.mapIn ty ex p)
  | st => st

/-- The statements `body`, each mapped (`Stmt.mapIn`). -/
def Stmt.blockMapIn (ty : Ty → Ty) (ex : Expr → Expr) : List Stmt → List Stmt
  | [] => []
  | st :: rest => Stmt.mapIn ty ex st :: Stmt.blockMapIn ty ex rest
end

/-- The function `fd` with `ty` applied to the types of its parameters,
its result and its body, and `ex` to its body's expressions. -/
def FunDecl.mapIn (ty : Ty → Ty) (ex : Expr → Expr) (fd : FunDecl) : FunDecl :=
  { fd with params := fd.params.map fun p => { p with ty := ty p.ty },
            result := ty fd.result, raises := fd.raises.map ty, body := Stmt.blockMapIn ty ex fd.body }

/-- The program `prog` with `f` applied to each function and each method,
initializer and destructor of its structs. -/
def mapFuns (prog : Program) (f : FunDecl → FunDecl) : Program :=
  { prog with
    funs := prog.funs.map f
    structs := prog.structs.map fun sd =>
      { sd with init := sd.init.map f, methods := sd.methods.map f, replacedInits := sd.replacedInits.map f,
                deinit := sd.deinit.map fun b => (f { name := "", params := [], result := .noneType, body := b }).body } }

/-- The call `f[a](…)` of a function `f` of the program, with
type arguments written, as the call of the instance it names
(`instanceName`), with its type arguments in the order of its type parameters
(`bindTypeArgs`). With one that reads as a value too, it reads as a call of
a value of `f` at an index. -/
def explicitCall (prog : Program) (e : Expr) : Expr :=
  let callee (f : Name) (as : List String) : Name :=
    let tps := ((prog.generics.lookup f).getD []).map (·.1)
    let as := bindTypeArgs tps as
    if !as.isEmpty && as.all (· == "_") then f else instanceName f as
  match e with
  | .callValue _ (.place (.index (.var f) a)) args =>
    if (findFun prog f).isNone then e else
      .call (callee f (((indices? a).getD [a]).map typeArgText)) args
  | .call f args => match decodeInstance f with
    | some (g, as) => if (findFun prog g).isSome then .call (callee g (as.filter (· != ""))) args else e
    | none => e
  | e => e

/-- The expression that makes a value of the type `t` with the arguments `args`,
as `t(…)` written in the program does. -/
def construct (t : Ty) (args : List Expr) : Expr :=
  match t with
  | .struct s => if s == staticName then .call "StaticString" args else
      if isTupleName s || isOptionalName s then .list t args else .call s args
  | .list u => if args.isEmpty then .list t [] else .listInit u args
  | .bool => .call "Bool" args
  | .string => .call "String" args
  | .noneType => .call "NoneType" args
  | .num .bool => .call NumTy.bool.name args
  | .num k => .call k.name args
  | .listIter _ (.pointer ..) => .list t args
  | .array .. => .call (Print.tyText t) args
  | t => if args.any fun e => (splitKeyword e).1.isSome then .call (Print.tyText t) args else .list t args

/-- The names of the types and calls in a declaration with the type
names `σ` replaced: the type arguments of
an instance's name, the type that a static call `T.m(…)` names, and the types
that a variant is asked for, `v[T]` and `v.isa[T]()` (#2059). The
construction of a type is the call that `made` gives for its name. -/
def renameCall (σ : List (Name × String)) (made : Name → Option (List Expr → Expr) := fun _ => none) :
    Expr → Expr
  | .call f args =>
    match (made f <|> (σ.lookup f).map .call), decodeInstance f with
    | some make, _ => make args
    | none, some (g, as) => .call (instanceName g (as.map (renameTypes σ [] ·.toList))) args
    | none, none => .call f args
  | .method p m args =>
    let p := match p with
      | .var t => .var ((σ.lookup t).getD t)
      | p => p
    let g := (m.takeWhile (· != '[')).toString
    .method p (if isVariantMethod m && m != g then g ++ renameTypes σ [] (m.drop g.length).toString.toList else m) args
  | .place (.var t) => .place (.var ((σ.lookup t).getD t))
  | e => e

/-- The methods that the archetype `a` with the bounds `bs` has: each
method of a trait that a bound is or inherits, by the order of the
traits, under its first name, with the trait replaced by `a`; the
comparisons of `Equatable` and `Comparable`, each taking another value of
`a` and giving a `Bool`; and what a prelude trait of one method requires
(`preludeRequirement`). -/
def boundMethods (prog : Program) (a : Name) (bs : List Name) : List FunDecl :=
  let probe : StructDecl :=
    { name := a, fields := [], copying := .none, fieldwiseInit := false, init := none,
      deinit := none, methods := [], conformances := bs, archetype := true }
  let fromTraits := (conformedTraits prog probe).foldl (fun (acc : List FunDecl) t =>
    acc ++ (t.methods.filter fun fd => !acc.any (·.name == fd.name)).map
      (FunDecl.renameStruct t.name a)) []
  let names := boundNames prog (prog.structs.length + 1) bs
  let compare (m : Name) : FunDecl :=
    ⟨m, [⟨.read, "self", .struct a⟩, ⟨.read, "other", .struct a⟩], .bool, [], none, false⟩
  let ops := (if names.contains "Equatable" || names.contains "Comparable" then ["__eq__", "__ne__"] else []) ++
    (if names.contains "Comparable" then ["__lt__", "__le__", "__gt__", "__ge__"] else []) ++
    (if names.contains "Identifiable" then ["__isnot__"] else [])
  fromTraits ++ (ops.map compare ++ names.filterMap (preludeRequirement a)).filter fun fd =>
    !fromTraits.any (·.name == fd.name)

/-- The archetype of the type parameter `t` of the generic function `g`,
with the bounds `bs`, whose static methods are its traits'. `Defaultable`
gives it an initializer that takes nothing, and `TrivialRegisterPassable` a
copy without a call. -/
def archetype (prog : Program) (g t : Name) (bs : List Name) : StructDecl :=
  let a := archetypeName g t
  let names := boundNames prog (prog.structs.length + 1) bs
  let ms := boundMethods prog a bs
  { name := a, fields := [], fieldwiseInit := false, deinit := none
    init := if !names.contains "Defaultable" then none else
      some ⟨"__init__", [⟨.out, "self", .struct a⟩], .noneType, [.whileLoop (.bool true) [.pass]], none, false⟩
    copying := if names.contains "ImplicitlyCopyable" || names.contains "TrivialRegisterPassable" then .implicit
      else if names.contains "Copyable" then .explicit else .none,
    -- What it inherits shows only in the initializer that moves a value.
    methods := ms, conformances := if names.contains "Movable" then (bs ++ ["Movable"]).eraseDups else bs,
    archetype := true, required := ms.map (·.name), registerPassable := names.contains "TrivialRegisterPassable",
    statics := (prog.structs.filter fun sd => sd.trait && names.contains sd.name).flatMap (·.statics) }

/-- The markers of the methods of the archetype `a`, each those of the
trait's method that it stands for (`boundMethods`). -/
def boundMarkers (prog : Program) (a : StructDecl) : List (Name × Markers) :=
  a.methods.filterMap fun fd =>
    ((conformedTraits prog a).find? fun t => t.methods.any (·.name == fd.name)).bind fun t =>
      (prog.markers.lookup (t.name ++ "." ++ fd.name)).map (a.name ++ "." ++ fd.name, ·)

/-- The program `prog` with the archetypes of the generic function `g`,
whose type parameters are `tps`, before `g` in the order of the
declarations, and with each parameter replaced by its archetype in `g`'s
declaration; for a generic method `S.m`, before the struct `S`, in the
method `m`. -/
def withArchetypesOf (prog : Program) (g : Name) (tps : List (Name × List Name)) : Program :=
  let σ := tps.map fun (t, _) => (t, archetypeName g t)
  let ty := Ty.substStructs (σ.map fun (t, a) => (t, .struct a))
  let arch := tps.map fun (t, bs) => archetype prog g t bs
  let n := prog.structs.length
  let entries := (List.range arch.length).zip arch |>.map fun (i, sd) =>
    Decl.struct (n + i) ((List.range sd.methods.length).map .method)
  let mapped (fd : FunDecl) := FunDecl.mapIn ty (renameCall σ) fd
  let prog := { prog with markers := prog.markers ++ arch.flatMap (boundMarkers prog) }
  match g.splitOn "." with
  | [s, m] =>
    let i := prog.structs.findIdx (·.name == s)
    { prog with
      structs := prog.structs.map (fun sd => if sd.name == s then
          { sd with methods := sd.methods.map fun fd => if fd.name == m then mapped fd else fd }
        else sd) ++ arch
      order := prog.order.flatMap fun d => match d with
        | .struct i' _ => if i' == i then entries ++ [d] else [d]
        | _ => [d] }
  | _ =>
    let j := prog.funs.findIdx (·.name == g)
    { prog with
      structs := prog.structs ++ arch
      funs := prog.funs.map fun fd => if fd.name == g then mapped fd else fd
      order := prog.order.flatMap fun d => if d == .func j then entries ++ [d] else [d] }

/-- The program `prog` with each call of an instance written with one
type argument read as such (`explicitCall`) and the archetypes of its
generic functions (`withArchetypesOf`). -/
def withArchetypes (prog : Program) : Program :=
  if prog.generics.isEmpty then prog else
  let prog := mapFuns prog (FunDecl.mapIn id (explicitCall prog))
  prog.generics.foldl (fun p (g, tps) => withArchetypesOf p g tps) prog

/-- The method call `e` in an instance whose type arguments `views` pairs
with their archetypes, marked with these (`viaMethod`) when the names of
the archetype's parameters matter: the call gives one, or the method of a
type argument has a parameter that takes its name alone. -/
def markVia (prog : Program) (views : List (Name × Name)) : Expr → Expr
  | .method p m args =>
    let alone := prog.markers.any fun (key, mk) => mk.star.isSome &&
      views.any fun (s, _) => baseName key == s ++ "." ++ m
    if alone || args.any (fun e => (splitKeyword e).1.isSome) then .method p (viaMethod views m) args
    else .method p m args
  | e => e

/-- The instance `f` of a generic function of the program `prog`, whose
archetypes stand in its declaration (`withArchetypes`): the declaration,
named `f`, with each archetype replaced by its type argument; none when
`f` names no instance that the program may declare (`instanceError`). -/
def instanceOf (prog : Program) (f : Name) : Option FunDecl := do
  let (g, args) ← decodeInstance f
  let tps ← prog.generics.lookup g
  guard (args.length == tps.length && (instanceError prog f).isNone)
  let fd ← genericDecl prog g
  let tys ← args.mapM fun a => (typeArgTy prog a).toOption
  let arch := tps.map (archetypeName g ·.1)
  let σ := arch.zip tys
  let call := markVia prog (args.zip arch) ∘ renameCall (arch.zip args) fun a => (σ.lookup a).map construct
  pure { FunDecl.mapIn (Ty.substStructs σ) call fd with name := f }

mutual
/-- The names of the structs in the type `t`. -/
def Ty.structNames : Ty → List Name
  | .struct s => [s]
  | .list t | .listIter t _ | .array t _ => Ty.structNames t
  | .fn ps r _ => FnParams.structNames ps ++ Ty.structNames r
  | _ => []

/-- The names of the structs in the types of the parameters `ps`. -/
def FnParams.structNames : FnParams → List Name
  | .nil => []
  | .cons _ _ t ps => Ty.structNames t ++ FnParams.structNames ps
end

/-- What `Expr.callNames` gives for a use of the name `x` that is no call. If
`x` is a function, its value may be called elsewhere. -/
def namedValue (x : Name) : Name := "$value of " ++ x

mutual
/-- The names of the functions that the place `p` calls, and of the structs
in the types written there, and what it names (`namedValue`). -/
def Place.callNames : Place → List Name
  | .var x => namedValue x :: if isLibraryName x then [x] else []
  | .field p _ | .transferred p => Place.callNames p
  | .index p i => Place.callNames p ++ Expr.callNames i
  | .deref _ e => Expr.callNames e

/-- The names of the functions that the expression `e` calls, or names
(`namedValue`). -/
def Expr.callNames : Expr → List Name
  | .place p | .transfer p | .copy p => Place.callNames p
  | .call f args => f :: Expr.listCallNames args
  | .method p m args =>
    -- The name of a type before a method, as in `Atomic[Int].load(p)`.
    let owner := match p with
      | .var s => if isAppliedName s then [s] else []
      | _ => Place.callNames p
    m :: owner ++ Expr.listCallNames args
  | .unary _ x | .temp _ x => Expr.callNames x
  | .binary _ x y => Expr.callNames x ++ Expr.callNames y
  | .list t es | .listInit t es => Ty.structNames t ++ Expr.listCallNames es
  | .callValue t c args => Ty.structNames t ++ Expr.callNames c ++ Expr.listCallNames args
  | .withDrops x .. => Expr.callNames x
  | .funRef f => [namedValue f]
  | _ => []

/-- The names of the functions that the expressions `es` call. -/
def Expr.listCallNames : List Expr → List Name
  | [] => []
  | e :: es => Expr.callNames e ++ Expr.listCallNames es
end

mutual
/-- The names of the functions that the statement `st` calls. -/
def Stmt.callNames : Stmt → List Name
  | .decl _ t init => Ty.structNames t ++ (init.map Expr.callNames).getD []
  | .refDecl _ e | .expr e | .discard e => Expr.callNames e
  | .assign p e => Place.callNames p ++ Expr.callNames e
  | .print args => "print" :: Expr.listCallNames args
  | .ifElse c x y => Expr.callNames c ++ Stmt.blockCallNames x ++ Stmt.blockCallNames y
  | .whileLoop c body => Expr.callNames c ++ Stmt.blockCallNames body
  | .ret value => (value.map Expr.callNames).getD []
  | _ => []

/-- The names of the functions that the statements `body` call. -/
def Stmt.blockCallNames : List Stmt → List Name
  | [] => []
  | st :: rest => Stmt.callNames st ++ Stmt.blockCallNames rest
end

/-- The names of the functions that the bodies of the program call, of the
instances of generic methods that they call as functions (`methodCallee`), and of
the types of vectors that one of these is an operation on. -/
def programCallNames (prog : Program) : List Name :=
  let bodies := prog.funs.map (·.body) ++ prog.structs.flatMap fun sd =>
    (sd.init.map (·.body)).toList ++ sd.deinit.toList ++ sd.methods.map (·.body)
  (bodies.flatMap Stmt.blockCallNames).flatMap fun f =>
    let instance? := ((calleeMethod f).map (·.2.1)).filter (·.endsWith "]")
    calleeName f :: instance?.toList ++ vectorStructs (calleeName f)

/-- The program `prog` with the functions `funs` declared after its other
declarations, and each of `methods` after the other members of the struct that
it names. -/
def Program.adding (prog : Program) (methods : List (Name × FunDecl)) (funs : List FunDecl) : Program :=
  let of (sd : StructDecl) := (methods.filter (·.1 == sd.name)).map (·.2)
  { prog with
    structs := prog.structs.map fun (sd : StructDecl) => { sd with methods := sd.methods ++ of sd }
    funs := prog.funs ++ funs
    order := if prog.order.isEmpty then [] else
      (prog.order.map fun (d : Decl) => match d with
        | .struct i ms => match prog.structs[i]? with
          | some sd => Decl.struct i (ms ++ (List.range (of sd).length).map (Member.method <| sd.methods.length + ·))
          | none => d
        | d => d) ++ (List.range funs.length).map (Decl.func <| prog.funs.length + ·) }

/-- The program `prog` with the instances `insts` declared after its other
declarations: an instance of a generic method `S.m`, named `S.m[…]`, as
a method of the struct `S`, after its other members. -/
def withInstances (prog : Program) (insts : List FunDecl) : Program :=
  let (methods, funs) := insts.partition fun fd =>
    (decodeInstance fd.name).any (·.1.contains '.')
  Program.adding prog (methods.map fun fd => ((fd.name.splitOn ".").headD "", fd)) funs

/-- Infers the program `base`, whose archetypes stand in its generic
functions (`withArchetypes`), with `infer`, with the instances `insts`
and then each other instance that an inferred body calls
(`instanceOf`), declared after the program's declarations, until the
bodies call no other or `fuel` rounds have passed. -/
def inferInstances (infer : Program → Program) (base : Program) :
    Nat → List FunDecl → Program
  | 0, insts => infer (withInstances base insts)
  | n + 1, insts =>
    let q := infer (withInstances base insts)
    let called := (programCallNames q).eraseDups.filter fun f => !insts.any (·.name == f)
    match called.filterMap (instanceOf base) with
    | [] => q
    | more => inferInstances infer base n (insts ++ more)

/-- The rounds of instances that inference makes at most
(`inferInstances`): an instance that calls a generic function at a type
deeper than its own makes another at each round. -/
def instanceRounds : Nat := 16

end MojoGrimoire.Parse
