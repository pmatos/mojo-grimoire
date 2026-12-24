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
marks `//`, after those that take no argument in brackets, and `*`, before
those that take theirs by name. -/
def ctParamTexts (last : CtKind) : List CtParam → List String
  | [] => if last == .inferred then ["//"] else []
  | p :: ps =>
    (if last == .inferred && p.kind != .inferred then ["//"] else []) ++
    (if p.kind == .keyword && last != .keyword && last != .variadic then ["*"] else []) ++
    ctParamText p :: ctParamTexts p.kind ps

/-- The parameters of the signature `sig` in brackets; nothing when it has
none. -/
def bracketsText (sig : CtSig) : String :=
  if sig.params.isEmpty then "" else "[" ++ ", ".intercalate (ctParamTexts .either sig.params) ++ "]"

/-- The claims of the signature `sig`, after `where`. -/
def claimsText (sig : CtSig) : String :=
  String.join (sig.claims.map (" where " ++ exprText 0 ·))

/-- The text of the constant named `x`, with its parameters, type, claims and
value. -/
def constText (x : Name) (sig : CtSig) (t : Ty) (value : Option Expr) : String :=
  "comptime " ++ x ++ bracketsText sig ++ (if t == .unknown then "" else ": " ++ tyText t) ++
    claimsText sig ++ (value.map (" = " ++ exprText 0 ·)).getD ""

/-- The signature of the declaration that the program keeps under `key`
(`signatureKey`), its type parameters in `generics` included. -/
def signatureOf (prog : Program) (key : Name) : CtSig :=
  (prog.signatures.lookup key).getD
    { params := ((prog.generics.lookup key).getD []).map fun (t, bs) => { name := t, bounds := bs } }

/-- The origin parameters that the pointers in a type name, each with what
such a pointer may do. -/
def typeOrigins : Ty → List (Name × PointerKind)
  | .listIter t (.pointer k (.parts ps)) =>
    ps.filterMap (fun p => (originName? p.root).map (·, k)) ++ typeOrigins t
  | .list t | .array t _ | .listIter t _ => typeOrigins t
  | _ => []

/-- The parameters in brackets of the function `fd` that its types name as
origins, `[o: Origin]`, which only those types record (#1822). -/
def originParams (fd : FunDecl) : List CtParam :=
  let named := (fd.params.map (·.ty) ++ [fd.result]).flatMap typeOrigins
  (named.map (·.1)).eraseDups.map fun o =>
    { name := o, bounds := [match named.lookup o with
        | some .changing => "MutOrigin"
        | some .reading => "ImmOrigin"
        | _ => "Origin"] }

/-- The program `prog`, in which the signature of each function that has
origin parameters names them first (`originParams`), but those that it
already names. -/
def withOriginParams (prog : Program) : Program :=
  let add (fd : FunDecl) (key : Name) : Option (Name × CtSig) :=
    let sig := signatureOf prog key
    let os := (originParams fd).filter fun o => !sig.params.any (·.name == o.name)
    if os.isEmpty then none else some (key, { sig with params := os ++ sig.params })
  let named (owner : Option Name) (fs : List FunDecl) := fs.zipIdx.filterMap fun (fd, i) =>
    add fd (signatureKey owner fd.name ((fs.take i).countP (·.name == fd.name)))
  let inits (sd : StructDecl) := (sd.earlierInits ++ sd.init.toList).zipIdx.filterMap fun (fd, i) =>
    add fd (signatureKey sd.name "__init__" i)
  let methods := prog.structs.flatMap fun sd => inits sd ++ named sd.name sd.methods
  { prog with signatures := named none prog.funs ++ methods ++ prog.signatures }

/-- The text of an argument of a decorator. -/
def decoratorArgText : DecoratorArg → String
  | .text s => stringText s
  | .number n => toString n
  | .level x => "." ++ x
  | .value e => exprText 0 e
  | .keyText k s => k ++ "=" ++ stringText s
  | .keyBool k b => k ++ "=" ++ (if b then "True" else "False")
  | .keyName k x => k ++ "=" ++ x
  | .other [] => "0.5"
  | .other xs => " + ".intercalate xs
  | .keyOther k => k ++ "=0"

/-- The text of a decorator. -/
def decoratorText (d : Decorator) : String :=
  "@" ++ d.name ++ (d.args.map fun as => "(" ++ ", ".intercalate (as.map decoratorArgText) ++ ")").getD ""

/-- The texts of the constants of `owner` that stand after exactly `k`
other declarations or members, or after more when `k` is the number of all
of them: the lines of each, its decorators first. One that an import declares stands in the import (`importLines`). -/
def constTexts (prog : Program) (owner : Option Name) (k size : Nat) : List (List String) :=
  (prog.constants.filter fun c =>
      c.owner == owner && !c.isForeign && (c.before == k || (k == size && c.before > k))).map
    fun c => ((prog.decorators.lookup (constantKey c.owner c.name)).getD []).map decoratorText ++
      [constText c.name c.sig c.ty c.value]

/-- The imports that the program `prog` needs: that of `Hasher`, when one of
its functions or methods takes a hasher, and those of the functions and types that it
imports and of the names of `std.ffi` that it declares (#1907). -/
def importLines (prog : Program) : List String :=
  let funs := prog.funs ++ prog.structs.flatMap (·.methods)
  let foreign := (prog.constants.filter (·.isForeign)).map (·.name)
  let imports := [("std.bit", prog.imported.filter bitFunctions.contains),
    ("std.math", prog.imported.filter mathFunctions.contains),
    ("std.memory", prog.imported.filter (importedOwners ++ allocationFunctions ++ memoryFunctions ++ blockFunctions ++
      stackFunctions ++ opaqueNames.map (·.1)).contains),
    ("std.memory.alloc", prog.imported.filter (· == bareAllocation)),
    ("std.os", prog.imported.filter environmentFunctions.contains),
    ("std.sys", prog.imported.filter (layoutFunctions ++ exitFunctions ++ adviceFunctions).contains),
    ("std.testing", prog.imported.filter assertFunctions.contains),
    ("std.time", prog.imported.filter clockFunctions.contains), ("std.ffi", foreign ++ prog.imported.filter (foreignTextName :: errorNames).contains),
    ("std.atomic", prog.imported.filter (· == "Atomic"))]
  (if funs.any (·.params.any (·.ty == .struct hasherName)) then ["from std.hash import Hasher"] else []) ++
    imports.filterMap fun (m, xs) => if xs.isEmpty then none else some (s!"from {m} import " ++ ", ".intercalate xs)

end MojoGrimoire.Print
