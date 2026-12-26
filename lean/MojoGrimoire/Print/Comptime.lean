import MojoGrimoire.Core.AnyTrait
import MojoGrimoire.Print.Expr
import MojoGrimoire.Core.Foreign

/-!
Printing what a program declares at compile time (#1814): parameters in
brackets, claims, and constants; and its imports.
-/

namespace MojoGrimoire.Print

open MojoGrimoire.Core

/-- The text of a parameter in brackets: its name, its bounds or its type,
and its default value. -/
def ctParamText (p : CtParam) : String :=
  let bound := if !p.bounds.isEmpty then ": " ++ " & ".intercalate p.bounds
    else if p.ty == .unknown then "" else ": " ++ tyText p.ty
  (if p.kind == .variadic then "*" else "") ++ p.name ++ bound ++ (p.default.map (" = " ++ exprText 0 ·)).getD ""

/-- The texts of the parameters `ps` after one of the kind `last`, with the
marks `//`, after those that take no argument in brackets, `/`, after those
that take theirs only by position, and `*`, before
those that take theirs by name. -/
def ctParamTexts (last : CtKind) : List CtParam → List String
  | [] => if last == .inferred then ["//"] else if last == .positional then ["/"] else []
  | p :: ps =>
    (if last == .inferred && p.kind != .inferred then ["//"] else []) ++
    (if last == .positional && p.kind != .positional then ["/"] else []) ++
    (if p.kind == .keyword && last != .keyword && last != .variadic then ["*"] else []) ++
    ctParamText p :: ctParamTexts p.kind ps

/-- The parameters of the signature `sig` in brackets; nothing when it has
none. -/
def bracketsText (sig : CtSig) : String :=
  if sig.params.isEmpty then "" else "[" ++ ", ".intercalate (ctParamTexts .either sig.params) ++ "]"

/-- The claims of the signature `sig`, after `where`. -/
def claimsText (sig : CtSig) : String :=
  String.join (sig.claims.map (" where " ++ exprText 0 ·))

/-- The text of the constant named `x`, with its parameters, the traits that
bound it, its type, claims and
value. -/
def constText (x : Name) (sig : CtSig) (t : Ty) (value : Option Expr) (bounds : List Name := []) : String :=
  "comptime " ++ x ++ bracketsText sig ++
    (if t != .unknown then ": " ++ tyText t else if bounds.isEmpty then "" else ": " ++ " & ".intercalate bounds) ++
    claimsText sig ++ (value.map (" = " ++ exprText 0 ·)).getD ""

/-- The signature of the declaration that the program keeps under `key`
(`signatureKey`), its type parameters in `generics` included. -/
def signatureOf (prog : Program) (key : Name) : CtSig :=
  (prog.signatures.lookup key).getD
    { params := ((prog.generics.lookup key).getD []).map fun (t, bs) => { name := t, bounds := bs } }

mutual
/-- The origin parameters that the pointers and the views in a type name, also in the
arguments of a type of tuples or of optional values, each with what such a pointer
may do. A view of a text only reads, also when its origin is a parameter that may
change what it names (`MojoGrimoire.Parse.namedByParam`). -/
def typeOrigins : Ty → List (Name × PointerKind)
  | .listIter t (.pointer k (.parts ps)) =>
    ps.filterMap (fun p => (originName? p.root).map (·, k)) ++ typeOrigins t
  | .listIter t (.held k (.parts ps)) =>
    ps.filterMap (fun p => (originName? p.root).map (·, if p.canChange? == some false then .inferred else k)) ++
      typeOrigins t
  | .list t | .array t _ | .listIter t _ => typeOrigins t
  | .struct s => (heldParts s).2.flatMap fun (k, o) => match o with
    | .parts ps => ps.filterMap fun p => (originName? p.root).map (·, k)
    | _ => []
  | .fn ps _ _ => FnParams.typeOrigins ps
  | _ => []

/-- The origin parameters that the types of `ps` name (`typeOrigins`). -/
def FnParams.typeOrigins : FnParams → List (Name × PointerKind)
  | .nil => []
  | .cons _ _ t ps => typeOrigins t ++ FnParams.typeOrigins ps
end

/-- What a program writes for the bound of an origin parameter. -/
def originBound (kind : Option PointerKind) : String :=
  match kind with
  | some .changing => "MutOrigin"
  | some .reading => "ImmOrigin"
  | _ => "Origin"

/-- The parameters in brackets of the function `fd` that its types and the
origins `refs` of its parameters and of its result name as origins, `[o:
Origin]`, which only those record (#1822). Those of its struct are not its
own. -/
def originParams (fd : FunDecl) (refs : List OriginPart) : List CtParam :=
  let kind (p : OriginPart) : PointerKind := match p.canChange? with
    | some true => .changing
    | some false => .reading
    | none => .inferred
  let named := refs.filterMap (fun p => (originName? p.root).map (·, kind p)) ++
    (fd.params.map (·.ty) ++ [fd.result]).flatMap typeOrigins
  ((named.map (·.1)).eraseDups.filter (!·.startsWith "Self.")).map fun o =>
    { name := o, bounds := [originBound (named.lookup o)] }

/-- The origin parameters of the struct `s`, which the program keeps as origins
under its name. -/
def structOrigins (prog : Program) (s : Name) : List CtParam :=
  (((prog.markers.lookup s).map (·.refs)).getD []).map fun (o, ps) =>
    let kind : Option PointerKind := (ps.head?.bind (·.canChange?)).map fun can => if can then .changing else .reading
    { name := (o.dropPrefix "Self.").toString, bounds := [originBound kind] }

/-- The program `prog`, in which the signature of each function and struct that has
origin parameters names them first (`originParams`), but those that it
already names. -/
def withOriginParams (prog : Program) : Program :=
  let add (fd : FunDecl) (owner : Option Name) (i : Nat) : Option (Name × CtSig) :=
    let key := signatureKey owner fd.name i
    let sig := signatureOf prog key
    let marks := prog.markers.lookup (overloadName (owner.elim fd.name (· ++ "." ++ fd.name)) i)
    let refs := (marks.map (·.refs.flatMap (·.2))).getD [] ++ fd.origin.getD []
    let os := (originParams fd refs).filter fun o => !sig.params.any (·.name == o.name)
    if os.isEmpty then none else some (key, { sig with params := os ++ sig.params })
  let named (owner : Option Name) (fs : List FunDecl) := fs.zipIdx.filterMap fun (fd, i) =>
    add fd owner ((fs.take i).countP (·.name == fd.name))
  let inits (sd : StructDecl) := (sd.earlierInits ++ sd.init.toList).zipIdx.filterMap fun (fd, i) =>
    add fd sd.name i
  let methods := prog.structs.flatMap fun sd => inits sd ++ named sd.name sd.methods
  let structs := prog.structs.filterMap fun sd =>
    let os := structOrigins prog sd.name
    if os.isEmpty then none else
      let sig := signatureOf prog sd.name
      let (inferred, rest) := sig.params.partition (·.kind == .inferred)
      some (sd.name, { sig with params := inferred ++ os ++ rest })
  { prog with signatures := named none prog.funs ++ methods ++ structs ++ prog.signatures }

/-- The text of an argument of a decorator. -/
def decoratorArgText : DecoratorArg → String
  | .text s => stringText s
  | .number n => toString n
  | .level x => "." ++ x
  -- In parentheses `.x` is a value, by itself it is the name of a level.
  | .value e => if e matches .call "$expected" _ then "(" ++ exprText 0 e ++ ")" else exprText 0 e
  | .keyText k s => k ++ "=" ++ stringText s
  | .keyBool k b => k ++ "=" ++ (if b then "True" else "False")
  | .keyName k x => k ++ "=" ++ x
  | .other [] => "0.5"
  | .other xs => " + ".intercalate xs
  | .keyOther k => k ++ "=0"

/-- The names of the constants and of the imports of `prog`. -/
def constantNames (prog : Program) : List Name := prog.constants.map (·.name) ++ prog.imported

/-- The text of a decorator, where the names in `constants` are those of constants. Of one
that is an expression (`expressionDecorator`), it is an expression with the same names. -/
def decoratorText (constants : List Name) (d : Decorator) : String :=
  let known := constants.headD "C"
  if d.name == expressionDecorator || d.name == calledDecorator then
    match d.args with
    | some [.other [], .level a] => "@" ++ known ++ "." ++ a ++ (if d.name == calledDecorator then "()" else "")
    | some [.other (x :: xs), .level a] =>
      let call := x ++ "." ++ a ++ "(" ++ ", ".intercalate xs ++ ")"
      if d.name == calledDecorator then "@" ++ call else if xs.isEmpty then "@" ++ x ++ "." ++ a else "@(" ++ call ++ ")"
    | some [.other xs, .text s] => "@" ++ stringText s ++ "(" ++ ", ".intercalate xs ++ ")"
    | some [.other xs] => if d.name == calledDecorator then "@" ++ known else "@(" ++ (if xs.isEmpty then "0.5" else " + ".intercalate xs) ++ ")"
    | _ => "@" ++ known
  else
  "@" ++ d.name ++ (d.args.map fun as => "(" ++ ", ".intercalate (as.map decoratorArgText) ++ ")").getD ""

/-- The texts of the constants of `owner` that stand after exactly `k`
other declarations or members, or after more when `k` is the number of all
of them: the lines of each, its decorators first. One that an import declares stands in the import (`importLines`). -/
def constTexts (prog : Program) (owner : Option Name) (k size : Nat) : List (List String) :=
  (prog.constants.filter fun c =>
      c.owner == owner && !c.isForeign && (c.before == k || (k == size && c.before > k))).map
    fun c => ((prog.decorators.lookup (constantKey c.owner c.name)).getD []).map (decoratorText (constantNames prog)) ++
      [constText c.name c.sig c.ty c.value c.bounds]

/-- The imports that the program `prog` needs: that of `Hasher`, when one of
its functions or methods takes any hasher, those of `DefaultHasher` and `DefaultHashBuilder`, and those of the functions and types that it
imports and of the names of `std.ffi` that it declares (#1907). -/
def importLines (prog : Program) : List String :=
  let funs := prog.funs ++ prog.structs.flatMap (·.methods)
  let foreign := (prog.constants.filter (·.isForeign)).map (·.name)
  let imports := [("std.hash", prog.imported.filter [defaultHasher, hashBuilder].contains), ("std.bit", prog.imported.filter bitFunctions.contains),
    ("std.math", prog.imported.filter mathFunctions.contains),
    ("std.format.tstring", prog.imported.filter (· == templateTrait)),
    ("std.memory", prog.imported.filter (importedOwners.erase managedOwner ++ allocationFunctions ++ memoryFunctions ++ blockFunctions ++
      stackFunctions ++ opaqueNames.map (·.1)).contains),
    ("std.memory.alloc", prog.imported.filter [bareAllocation, managedOwner].contains),
    ("std.os", prog.imported.filter environmentFunctions.contains),
    ("std.sys", prog.imported.filter (layoutFunctions ++ exitFunctions ++ adviceFunctions).contains),
    ("std.testing", prog.imported.filter assertFunctions.contains),
    ("std.time", prog.imported.filter clockFunctions.contains), ("std.ffi", foreign ++ prog.imported.filter (foreignTextName :: errorNames).contains),
    ("std.atomic", prog.imported.filter ["Atomic", "fence"].contains),
    ("std.collections.dict", prog.imported.filter (· == "DictKeyError")),
    ("std.collections.optional", prog.imported.filter (· == "EmptyOptionalError"))]
  (if funs.any (·.params.any (·.ty == .struct anyHasherName)) then ["from std.hash import Hasher"] else []) ++
    imports.filterMap fun (m, xs) => if xs.isEmpty then none else some (s!"from {m} import " ++ ", ".intercalate xs)

end MojoGrimoire.Print
