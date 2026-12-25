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
  .fn (FnParams.unnamedPacks plain (!ps.formals.any (·.kind == .variadic)) ps) r effect

/-- The text `s` as part of a name: each character but a letter or a digit is the letters of its number, in
base 16, between two `_`, so that no two texts give one name. -/
def namePart (s : String) : String :=
  String.join (s.toList.map fun c => if c.isAlphanum then c.toString else
    "_" ++ String.ofList ((Nat.toDigits 16 c.toNat).map fun d => Char.ofNat (d.toNat + if d.isDigit then 49 else 10)) ++ "_")

/-- The name of the struct that stands for the function type `t`. -/
def calledName? : Ty → Option Name
  | .fn ps r effect => some (typeMark ++ namePart (functionTrait (packType false ps r effect)))
  | _ => none

/-- Whether the function type with the parameters `ps` and the result `r` takes any number of
arguments and is one that the checks accept: the program `prog` or the language has each type that it names. -/
def standsForStruct (prog : Program) (ps : FnParams) (r : Ty) : Bool :=
  let t := Ty.fn ps r .plain
  ps.formals.any (·.takesMany) && !badParamOrder t && (repeatedParam [] ps).isNone && (Ty.structNames t).all fun s =>
    (findStruct prog s).isSome || preludeTypes.contains s || !s.all fun c => c.isAlphanum || c == '_'

mutual
/-- The type `t` with the structs that its function types stand for in their places. -/
def Ty.called (prog : Program) : Ty → Ty
  | .list t => .list (Ty.called prog t)
  | .array t n => .array (Ty.called prog t) n
  | .fn ps r effect =>
    let t := Ty.fn (FnParams.called prog ps) (Ty.called prog r) effect
    if standsForStruct prog ps r then ((calledName? t).map Ty.struct).getD t else t
  | t => t

/-- The parameters `ps` of a function type, each with `Ty.called`. -/
def FnParams.called (prog : Program) : FnParams → FnParams
  | .nil => .nil
  | .cons x c t ps => .cons x c (Ty.called prog t) (FnParams.called prog ps)
end

mutual
/-- The function types in the type `t` that stand for structs, the inner ones first. -/
def Ty.calledTypes (prog : Program) : Ty → List Ty
  | .list t | .array t _ => Ty.calledTypes prog t
  | .fn ps r effect =>
    let t := packType false (FnParams.called prog ps) (Ty.called prog r) effect
    FnParams.calledTypes prog ps ++ Ty.calledTypes prog r ++ if standsForStruct prog ps r then [t] else []
  | _ => []

/-- Those in the parameters `ps` (`Ty.calledTypes`). -/
def FnParams.calledTypes (prog : Program) : FnParams → List Ty
  | .nil => []
  | .cons _ _ t ps => Ty.calledTypes prog t ++ FnParams.calledTypes prog ps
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

/-- The functions of the program that take any number of arguments and that some
expression names as a value: neither overloaded nor generic, and with a result that is no reference. -/
def calledValues (prog : Program) : List FunDecl :=
  let many := prog.funs.filter fun fd => (fd.params.any fun p => (packOf? p.name).isSome || (keywordsOf? p.name).isSome) &&
    fd.origin.isNone && (prog.generics.lookup fd.name).isNone && prog.funs.countP (·.name == fd.name) == 1 &&
    fd.params.all (·.conv != .out)
  if many.isEmpty then [] else
    let bodies := prog.funs.map (·.body) ++ prog.structs.flatMap fun sd =>
      sd.deinit.toList ++ (sd.replacedInits ++ sd.init.toList ++ sd.methods).map (·.body)
    many.filter fun fd => bodies.any (namedIn fd.name)

/-- The struct that stands for the function type `t`, called `s`. Its values are the functions `fs`, each with its
number, and those of the types `others` convert to it. -/
def calledStruct (s : Name) (t : Ty) (fs : List (Nat × FunDecl)) (others : List Name) : StructDecl × Markers × List (Name × Expr) :=
  let self := "$self"
  let which := "which"
  let (ps, r) := match t with
    | .fn ps r _ => (ps.toList, r)
    | t => ([], t)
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
  let call (f : FunDecl) : List Stmt :=
    if r == .noneType then [.expr (.call f.name given)] else [.ret (some (.call f.name given))]
  let body := match fs.reverse with
    | [] => [.whileLoop (.bool true) [.pass]]
    | (_, last) :: rest => rest.foldl (init := call last) fun other (n, f) =>
      [.ifElse (.binary .eq (.place (.field (.var self) which)) (.int n)) (call f) other]
  let from_ (u : Name) : FunDecl :=
    { name := "__init__", params := [⟨.out, "self", .struct s⟩, ⟨.read, "other", .struct u⟩], result := .noneType
      body := [.assign (.field (.var "self") which) (.place (.field (.var "other") which))] }
  let inits := others.map from_
  let slash := (formals.takeWhile (·.2.kind == .positional)).length
  let sd : StructDecl :=
    { name := s, fields := [(which, .int)], copying := .implicit, fieldwiseInit := true
      init := inits.getLast?, replacedInits := inits.dropLast, implicitInits := List.range inits.length
      deinit := none, registerPassable := true
      methods := [{ name := "__call__", params := ⟨.read, self, .struct s⟩ :: formals.map (·.1), result := r, body
                    raises := .ofFnTy t }]
      conformances := ["TrivialRegisterPassable"] }
  let star := formals.findIdx? fun (_, f) => f.kind == .keyword || f.kind == .variadic
  let markers : Markers :=
    { slash := if slash == 0 then none else some (slash + 1)
      star := star.map fun i => if ((formals[i]?).map (·.2.kind)) == some .variadic then i + 2 else i + 1 }
  (sd, markers, formals.filterMap fun (p, f) => f.default.map (p.name, ·))

/-- The functions that `calledValues` gives, each with its type. -/
def calledFunctions (prog : Program) : List (FunDecl × Ty) := (calledValues prog).map fun fd => (fd, funTy prog fd)

/-- The function types of the program that stand for structs, those of the functions `fs` too, the inner ones first. -/
def calledTypes (prog : Program) (fs : List (FunDecl × Ty)) : List Ty :=
  ((programTypes prog).flatMap (Ty.calledTypes prog) ++ fs.flatMap fun (_, t) => Ty.calledTypes prog t).eraseDups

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
  let plain : Ty → Ty
    | .fn ps r effect => packType true ps r effect
    | t => t
  let named : List (Name × Ty) := written.filterMap fun t => (calledName? t).map fun s => (s, t)
  let numbered : List (Nat × FunDecl × Ty) := fs.zipIdx.map fun ((fd, t), i) => (i, fd, (Ty.calledTypes prog t).getLastD t)
  let decls := named.map fun ((s, t) : Name × Ty) =>
    let same (u : Ty) : Bool := plain u == plain t
    let own := numbered.filterMap fun ((i, fd, u) : Nat × FunDecl × Ty) => if same u then some (i, fd) else none
    let others := named.filterMap fun ((o, u) : Name × Ty) => if o != s && same u then some o else none
    calledStruct s t own others
  let makers := numbered.filterMap fun (i, fd, t) => (calledName? t).map fun s =>
    ({ name := valueMaker fd.name, params := [], result := .struct s
       body := [.ret (some (.call s [.int i]))] } : FunDecl)
  let prog' := mapFuns prog (FunDecl.mapIn (Ty.called prog) id)
  let structs := prog'.structs.map fun sd => { sd with fields := sd.fields.map fun (x, t) => (x, Ty.called prog t) }
  let key (sd : StructDecl) := sd.name ++ ".__call__"
  let prog' : Program := { prog' with
    structs := structs ++ decls.map (·.1)
    markers := prog'.markers ++ decls.map fun (sd, m, _) => (key sd, m)
    defaults := prog'.defaults ++ decls.filterMap fun (sd, _, ds) => if ds.isEmpty then none else some (key sd, ds)
    order := if prog'.order.isEmpty then [] else
      prog'.order ++ decls.mapIdx fun i (sd, _) => .struct (structs.length + i) sd.defaultMembers }
  Program.adding prog' [] makers

end MojoGrimoire.Parse
