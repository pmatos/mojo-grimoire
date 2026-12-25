import MojoGrimoire.Check.TypeNames
import MojoGrimoire.Check.FnTypes
import MojoGrimoire.Parse.PackBody

/-!
Functions that take any number of arguments, used as values (#1917).

A value of the type `def(*Int) thin -> Int` is called with any number of arguments,
while the model has a copy of the function for each number. So the type
stands for a struct (`calledStruct`) that says which function of the program its value is, by a
number. Its `__call__` has the parameters of the type, and calls that function
with what it is given. The copies are then those of an ordinary method.

Two such types are the same when they differ only in the name of `*xs`, or of `**k`
where there is no `*xs`. One converts to another that differs from it in the names of
parameters that also take an argument by position, and in default values. No other
function type converts to one.

A type whose result is a reference, `def(mut s: S) thin -> ref [s.n] Int`, stands for such a struct
too (#934): its `__call__` returns the reference that the function gives. It converts to a type with
the same parameters whose reference names more places, and to one whose result is the value; so that
type is a struct as well in a program with such a function.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The parameters `ps` of a function type without the names of `*xs` and, where they have no `*xs`
(`keywords`), of `**k`. With `plain`, of the other names only those that a call must write are left, and no
default value. -/
def FnParams.unnamedPacks (plain keywords : Bool) : FnParams → FnParams
  | .nil => .nil
  | .cons x c t ps =>
    if x == some raisesName then .cons x c t ps else
    let p := typeFormal x
    let bare := { p with name := "", default := none }
    let x := match p.kind with
      | .variadic => bare.encode
      | .keywords => { bare with name := if keywords then "" else bareName p.name }.encode
      | .keyword => if plain then ({ p with default := none } : Formal).encode else x
      | _ => if plain then none else x
    .cons x c t (FnParams.unnamedPacks plain keywords ps)

/-- The type of functions with the parameters `ps`, the result `r` and the effect `effect` that says all that
matters for which struct stands for it, or, with `plain`, for which others convert to it. -/
def packType (plain : Bool) (ps : FnParams) (r : Ty) (effect : Effect) : Ty :=
  .fn (FnParams.unnamedPacks plain (!ps.formals.any (·.kind == .variadic)) ps)
    (resultByPosition (ps.formals.map (bareName ·.name)) r) effect

/-- The text `s` as part of a name: each character but a letter or a digit is the letters of its number, in
base 16, between two `_`, so that no two texts give one name. -/
def namePart (s : String) : String :=
  String.join (s.toList.map fun c => if c.isAlphanum then c.toString else
    "_" ++ String.ofList ((Nat.toDigits 16 c.toNat).map fun d => Char.ofNat (d.toNat + if d.isDigit then 49 else 10)) ++ "_")

/-- The name of the struct that stands for the function type `t`. -/
def calledName? : Ty → Option Name
  | .fn ps r effect => some (typeMark ++ namePart (functionTrait (packType false ps r effect)))
  | _ => none

/-- Whether the parameters `ps` and `qs` are the same but for `ref` ones among `qs`, for which `ps` has
`read` ones too. -/
def readsForRefs : FnParams → FnParams → Bool
  | .nil, .nil => true
  | .cons x c t ps, .cons y d u qs => x == y && (c == d || c == .read && d == .ref) && t == u && readsForRefs ps qs
  | _, _ => false

/-- Whether functions of the type `t` can stand where one of the type `u` is expected: only the names of
the parameters and default values differ, `read` parameters stand for `ref` ones (#934), or the result `t`
is a reference and that of `u` one that it converts to (`resultConverts`). -/
def typeConverts (t u : Ty) : Bool :=
  match t, u with
  | .fn ps r e, .fn qs s f => match packType true ps r e, packType true qs s f with
    | .fn ps r e, .fn qs s f => (ps == qs || readsForRefs ps qs) && e == f && resultConverts r s
    | _, _ => false
  | _, _ => false

/-- Whether the function types `t` and `u` have the same result, by the positions of the parameters. -/
def sameResult (t u : Ty) : Bool :=
  match t, u with
  | .fn ps r e, .fn qs s f => match packType true ps r e, packType true qs s f with
    | .fn _ r _, .fn _ s _ => r == s
    | _, _ => false
  | _, _ => false

/-- Whether the function `fd` is one whose name can be a value: it is not overloaded and has no parameters in
brackets, none for an origin either, but where `refs` says that a bound takes such a function. -/
def isNamedValue (prog : Program) (fd : FunDecl) (refs := false) : Bool :=
  (prog.generics.lookup fd.name).isNone && prog.funs.countP (·.name == fd.name) == 1 &&
    fd.params.all (fun p => p.conv != .out && (refs || p.conv != .ref)) &&
    (fd.origin.getD []).all fun o => fd.params.any (·.name == o.root)

/-- Whether `f` is the name of an instance that compile-time code makes: that of its declaration, `__v` and
a number. -/
def isMadeInstance (f : Name) : Bool :=
  match (f.splitOn "__v").reverse with
  | n :: _ :: _ => n.isNat
  | _ => false

/-- The types of functions with a `ref` parameter that a function type bounds: each is the type of a
parameter of an instance, since no other parameter has one (`takesReference`, #934). -/
def boundReferences (prog : Program) : List Ty :=
  prog.funs.flatMap fun fd => if isMadeInstance fd.name then (fd.params.map (·.ty)).filter takesReference else []

/-- The types of functions that go by reference: those of the functions of the program that return references
and that can be values, and `boundReferences`. -/
def referenceTypes (prog : Program) : List Ty :=
  (prog.funs.filter fun fd => fd.origin.isSome && isNamedValue prog fd).map (functionTy prog) ++ boundReferences prog

/-- Whether a value of the type `t` can hold a function of the type `u`, one of `referenceTypes`, or `u` a function
of the type `t` in a `ref` parameter's place. -/
def meetsReference (u t : Ty) : Bool := typeConverts u t || (takesReference u && typeConverts t u)

/-- Whether the function type `t` takes any number of arguments, or has a reference as its result, or is one
that goes with one of the types `refs` (`meetsReference`); and is one that the checks accept: the program `prog` or
the language has each type that it names. -/
def standsForStruct (prog : Program) (refs : List Ty) (t : Ty) : Bool :=
  match t with
  | .fn ps r _ => (appliedGeneric? r).isNone &&
    (ps.formals.any (·.takesMany) || (referenceResult? r).isSome || refs.any (meetsReference · t)) &&
    !badParamOrder t && (repeatedParam [] ps).isNone && (placesError prog ps r).isNone && (Ty.structNames t).all fun s =>
      (findStruct prog s).isSome || preludeTypes.contains s || !s.all fun c => c.isAlphanum || c == '_'
  | _ => false

mutual
/-- The type `t` with the structs that its function types stand for, where `stands` holds, in their places. -/
def Ty.called (stands : Ty → Bool) : Ty → Ty
  | .list t => .list (Ty.called stands t)
  | .array t n => .array (Ty.called stands t) n
  | .fn ps r effect =>
    let t := Ty.fn (FnParams.called stands ps) (Ty.called stands r) effect
    if stands (.fn ps r effect) then ((calledName? t).map Ty.struct).getD t else t
  | t => t

/-- The parameters `ps` of a function type, each with `Ty.called`. -/
def FnParams.called (stands : Ty → Bool) : FnParams → FnParams
  | .nil => .nil
  | .cons x c t ps => .cons x c (Ty.called stands t) (FnParams.called stands ps)
end

mutual
/-- The function types in the type `t` that stand for structs, the inner ones first. -/
def Ty.calledTypes (stands : Ty → Bool) : Ty → List Ty
  | .list t | .array t _ => Ty.calledTypes stands t
  | .fn ps r effect =>
    let t := packType false (FnParams.called stands ps) (Ty.called stands r) effect
    FnParams.calledTypes stands ps ++ Ty.calledTypes stands r ++ if stands (.fn ps r effect) then [t] else []
  | _ => []

/-- Those in the parameters `ps` (`Ty.calledTypes`). -/
def FnParams.calledTypes (stands : Ty → Bool) : FnParams → List Ty
  | .nil => []
  | .cons _ _ t ps => Ty.calledTypes stands t ++ FnParams.calledTypes stands ps
end

mutual
/-- The types that the statement `s` writes for its variables. -/
def Stmt.writtenTypes : Stmt → List Ty
  | .decl _ t _ => [t]
  | .ifElse _ x y => Stmt.blockWrittenTypes x ++ Stmt.blockWrittenTypes y
  | .whileLoop _ body => Stmt.blockWrittenTypes body
  | _ => []

/-- Those that the statements `body` write (`Stmt.writtenTypes`). -/
def Stmt.blockWrittenTypes : List Stmt → List Ty
  | [] => []
  | s :: rest => Stmt.writtenTypes s ++ Stmt.blockWrittenTypes rest
end

/-- The functions of the program and the members of its structs that have a body. -/
def programBodies (prog : Program) : List FunDecl :=
  prog.funs ++ prog.structs.flatMap fun sd => sd.replacedInits ++ sd.init.toList ++ sd.methods

/-- The types that the program writes in its signatures, its fields and its bodies. -/
def programTypes (prog : Program) : List Ty :=
  (programBodies prog).flatMap (fun fd => fd.result :: fd.params.map (·.ty) ++ Stmt.blockWrittenTypes fd.body) ++
    prog.structs.flatMap fun sd => sd.fields.map (·.2) ++ Stmt.blockWrittenTypes (sd.deinit.getD [])

/-- The functions of the program that some expression names as a value and that take any number of
arguments or return a reference, or that stand beside one of the latter: neither overloaded nor generic. -/
def calledValues (prog : Program) : List FunDecl :=
  let refs := referenceTypes prog
  let bounds := boundReferences prog
  let many := prog.funs.filter fun fd =>
    let t := functionTy prog fd
    let bounded := bounds.any (typeConverts t)
    (fd.origin.isSome || fd.params.any (fun p => (packOf? p.name).isSome || (keywordsOf? p.name).isSome) ||
      bounded || refs.any (typeConverts · t)) && isNamedValue prog fd bounded
  if many.isEmpty then [] else
    let bodies := prog.funs.map (·.body) ++ prog.structs.flatMap fun sd =>
      sd.deinit.toList ++ (sd.replacedInits ++ sd.init.toList ++ sd.methods).map (·.body)
    many.filter fun fd => bodies.any (namedIn fd.name)

/-- The struct that stands for the function type `t`, called `s`. Its values are the functions `fs`, each with its
number, and those of the types `others` convert to it, with whether the results are the same: where they
are not, only the name of a function converts. -/
def calledStruct (s : Name) (t : Ty) (fs : List (Nat × FunDecl)) (others : List (Name × Bool)) : StructDecl × Markers × List (Name × Expr) :=
  let self := "$called"
  let which := "which"
  let (ps, r) := match t with
    | .fn ps r _ => (ps.toList, r)
    | t => ([], t)
  let (places, r) := match referenceResult? r with
    | some (os, t) => (some os, t)
    | none => (none, r)
  let formals := ps.zipIdx.map fun ((x, c, t), i) =>
    let p := typeFormal x
    let name := match p.kind with
      | .variadic => packName "$xs"
      | .keywords => keywordsMark ++ "$k"
      | _ => if p.name == "" then s!"${i}" else p.name
    ((⟨c, name, t⟩ : Param), p)
  let given := formals.map fun (p, f) =>
    let x := bareName p.name
    let e : Expr := if p.conv == .owned then .transfer (.var x) else .place (.var x)
    match f.kind with
    | .variadic => .call unpackCall [e]
    | .keywords => keywordArg keywordsMark e
    | .keyword => keywordArg p.name e
    | _ => e
  let origin := places.map (·.map fun o =>
    { o with root := ((formals.zipIdx.find? (positionName ·.2 == o.root)).map (bareName ·.1.1.name)).getD o.root })
  -- The value that a reference names is copied, also when only `.copy()` copies it.
  let copied (e : Expr) : Expr := if r matches .struct _ | .list _ | .array .. then .copy (.deref "$refCalled" e) else e
  let call (f : FunDecl) : List Stmt :=
    let e := Expr.call f.name given
    if r == .noneType then [.expr e] else [.ret (some (if f.origin.isSome && origin.isNone then copied e else e))]
  let body := match fs.reverse with
    | [] => [.whileLoop (.bool true) [.pass]]
    | (_, last) :: rest => rest.foldl (init := call last) fun other (n, f) =>
      [.ifElse (.binary .eq (.place (.field (.var self) which)) (.int n)) (call f) other]
  let from_ : Name × Bool → FunDecl := fun (u, same) =>
    let other := if same then "other" else namedFunction
    { name := "__init__", params := [⟨.out, "self", .struct s⟩, ⟨.read, other, .struct u⟩], result := .noneType
      body := [.assign (.field (.var "self") which) (.place (.field (.var other) which))] }
  let inits := others.map from_
  let slash := (formals.takeWhile (·.2.kind == .positional)).length
  let sd : StructDecl :=
    { name := s, fields := [(which, .int)], copying := .implicit, fieldwiseInit := true
      init := inits.getLast?, replacedInits := inits.dropLast, implicitInits := List.range inits.length
      deinit := none, registerPassable := true
      methods := [{ name := "__call__", params := ⟨.read, self, .struct s⟩ :: formals.map (·.1), result := r, body, origin
                    raises := .ofFnTy t }]
      conformances := ["TrivialRegisterPassable"] }
  let star := formals.findIdx? fun (_, f) => f.kind == .keyword || f.kind == .variadic
  let markers : Markers :=
    { slash := if slash == 0 then none else some (slash + 1)
      star := star.map fun i => if ((formals[i]?).map (·.2.kind)) == some .variadic then i + 2 else i + 1 }
  (sd, markers, formals.filterMap fun (p, f) => f.default.map (p.name, ·))

/-- The functions that `calledValues` gives, each with its type. -/
def calledFunctions (prog : Program) : List (FunDecl × Ty) := (calledValues prog).map fun fd => (fd, functionTy prog fd)

/-- The function types of the program that stand for structs, those of the functions `fs` too, the inner ones first. -/
def calledTypes (prog : Program) (fs : List (FunDecl × Ty)) : List Ty :=
  let stands := standsForStruct prog (referenceTypes prog)
  ((programTypes prog).flatMap (Ty.calledTypes stands) ++ fs.flatMap fun (_, t) => Ty.calledTypes stands t).eraseDups

/-- The function `fd`, as inferred in the program that `prog` stands for, with the function types again in the
places of the structs that stand for them (`withCalledValues`). -/
def withFunctionTypes (prog : Program) (fd : FunDecl) : FunDecl :=
  (calledTypes prog (calledFunctions prog)).reverse.foldl (init := fd) fun fd t => match calledName? t with
    | some s => FunDecl.mapIn (Ty.substStructs [(s, t)]) id fd
    | none => fd

/-- The program `prog` with a struct for each type of functions that take any number of arguments
(`calledStruct`), in the place of the type, and a function that gives each such function that is used
as a value (`valueMaker`). -/
def withCalledValues (prog : Program) : Program :=
  let fs := calledFunctions prog
  let written := calledTypes prog fs
  if written.isEmpty then prog else
  let stands := standsForStruct prog (referenceTypes prog)
  let named : List (Name × Ty) := written.filterMap fun t => (calledName? t).map fun s => (s, t)
  let numbered : List (Nat × FunDecl × Ty) := fs.zipIdx.map fun ((fd, t), i) => (i, fd, (Ty.calledTypes stands t).getLastD t)
  let decls := named.map fun ((s, t) : Name × Ty) =>
    let own := numbered.filterMap fun ((i, fd, u) : Nat × FunDecl × Ty) => if typeConverts u t then some (i, fd) else none
    let others := named.filterMap fun ((o, u) : Name × Ty) => if o != s && typeConverts u t then some (o, sameResult u t) else none
    calledStruct s t own others
  let makers := numbered.filterMap fun (i, fd, t) => (calledName? t).map fun s =>
    ({ name := valueMaker fd.name, params := [], result := .struct s
       body := [.ret (some (.call s [.int i]))] } : FunDecl)
  -- Only a parameter of an instance may have a type of functions with a `ref` parameter.
  let prog' := mapFuns prog fun fd =>
    FunDecl.mapIn (Ty.called fun t => (isMadeInstance fd.name || !takesReference t) && stands t) id fd
  let structs := prog'.structs.map fun sd => { sd with fields := sd.fields.map fun (x, t) => (x, Ty.called stands t) }
  let key (sd : StructDecl) := sd.name ++ ".__call__"
  let prog' : Program := { prog' with
    structs := structs ++ decls.map (·.1)
    markers := prog'.markers ++ decls.map fun (sd, m, _) => (key sd, m)
    defaults := prog'.defaults ++ decls.filterMap fun (sd, _, ds) => if ds.isEmpty then none else some (key sd, ds)
    order := if prog'.order.isEmpty then [] else
      prog'.order ++ decls.mapIdx fun i (sd, _) => .struct (structs.length + i) sd.defaultMembers }
  Program.adding prog' [] makers

end MojoGrimoire.Parse
