import MojoGrimoire.Check.PreludeTraits
import MojoGrimoire.Core.HelperNames
import MojoGrimoire.Check.PreludeNames
import MojoGrimoire.Core.Dict
import MojoGrimoire.Parse.FileConstants
import MojoGrimoire.Parse.NumberHelperSource
import MojoGrimoire.Parse.Parser
import MojoGrimoire.Core.Foreign
import MojoGrimoire.Parse.LibraryPackages
import MojoGrimoire.Parse.TemporarySource
import Std.Data.HashSet

/-!
The imports of a file (#1770), without which it has no `Set`.

`from std.hash import Hasher` brings a name of the standard library into
scope, for the whole file wherever the line stands. Only names that the
model has are read, each from the module that declares it, or a module that
passes it on (`libraryTable`, #2079), under its own name. The prelude has all of them but `Hasher`,
`DictEntry`, `Atomic` and the functions of `importedFunctions` and `std.ffi`, so
importing another changes nothing. A name of `std.ffi` is a constant of the file
(`MojoGrimoire.Core.foreignImport?`, #1907).
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- The constants of `std.math`, each a literal of its value. -/
def mathConstants : List (Name × Decimal) :=
  [("pi", ⟨3141592653589793238462643383279502884, -36⟩), ("tau", ⟨6283185307179586476925286766559005768, -36⟩),
   ("e", ⟨2718281828459045235360287471352662498, -36⟩)]

/-- The constants of the library that stand for the tokens of their value. -/
def writtenConstants : List (Name × List Tok) :=
  (mathConstants ++ ownConstants).map (fun (x, v) => (x, [.float v])) ++ openConstants ++ kindConstants

/-- The names of the library that the model has and a file must import, by a
module that has them, and some that every file has. -/
def modelled : List (String × List Name) :=
  [("std.atomic", ["Atomic", "Ordering", "fence"]),
    ("std.collections", ["BinaryHeap", "BitSet", "Counter", "Deque", "Dict", "LinkedList", "List", "Optional", "Set", "StringDict"]), ("std.collections.set", ["Set"]),
    ("std.collections.counter", ["Counter", "CountTuple"]), ("std.collections.deque", ["Deque"]),
    ("std.utils", ["Index", "IndexList", "StaticTuple", "Variant"]), ("std.utils.variant", ["Variant"]),
    ("std.utils.static_tuple", ["StaticTuple"]), ("std.utils.index", ["Index", "IndexList"]),
   ("std.collections.dict", ["Dict", "DictEntry", "DictKeyError", "EmptyDictError", "StringDict"]),
   ("std.builtin.builtin_slice", ["Slice", "slice", "ContiguousSlice", "StridedSlice"]),
   ("std.collections.optional", ["EmptyOptionalError", "Optional"]),
   ("std.complex", [complexAbs]),
   ("std.ffi", externalCall :: foreignTypes.map (·.1) ++ foreignTextName :: errorNames),
   ("std.io", ["FileDescriptor", "IOError", "IOErrorKind"]), ("std.io.file", openConstants.map (·.1)),
   ("std.format.tstring", [templateTrait]),
   ("std.hash", ["Hashable", "Hasher", defaultHasher, hashBuilder, "hash"]),
   ("std.memory", Check.pointerNames.map (·.1) ++ importedOwners.erase managedOwner ++ allocationFunctions ++ memoryFunctions ++ blockFunctions ++ stackFunctions ++
     opaqueNames.map (·.1)),
   ("std.memory.alloc", [allocationOwner, thinOwner, managedOwner, layoutOwner, bareAllocation] ++ allocationFunctions),
   ("std.memory.arc_pointer", [sharedOwner]),
   ("std.memory.maybe_uninit", [maybeOwner]),
   ("std.memory.memory", blockFunctions),
   ("std.memory.owned_pointer", [singleOwner]),
   ("std.memory.pointer", Check.pointerNames.map (·.1)),
   ("std.memory.stack_allocation", stackFunctions),
   ("std.memory.unsafe", memoryFunctions),
   ("std.hash.hash", ["Hashable", "hash"]),
   ("std.hash.hasher", ["Hasher", defaultHasher, hashBuilder]),
   ("std.reflection", ["reflect", "Reflected", "reflect_fn"]),
   ("std.sys", ["argv", "stderr", "stdin", "stdout"] ++ layoutFunctions ++ buildFunctions.filter (questionModule · == "std.sys") ++
     machineFunctions ++ exitFunctions ++ adviceFunctions),
   ("std.sys.arg", ["argv"]),
   ("std.sys.terminate", exitFunctions),
   ("std.sys._assembly", ["inlined_assembly"]),
   ("std.sys.compile", ["is_defined", "get_defined_int"]),
   ("std.sys.defines", ["is_defined", "get_defined_int", "get_defined_bool"]),
   ("std.sys.info", ["CompilationTarget", "is_gpu", "has_accelerator", "simd_width_of", "simd_byte_width",
     "simd_bit_width", "bit_width_of", "is_64bit", "is_32bit"] ++ layoutFunctions),
   ("std.sys.intrinsics", ["is_gpu", "llvm_intrinsic", "_RegisterPackType"] ++ adviceFunctions),
   ("std.itertools", iterationFunctions),
   ("std.math", mathFunctions ++ mathConstants.map (·.1) ++ Check.mathTraitNames),
   ("std.math.constants", ownConstants.map (·.1)),
   ("std.algorithm", ["vectorize"]),
   ("std.algorithm.functional", ["vectorize"]),
   ("std.bit", bitFunctions),
   ("std.testing", assertFunctions ++ ["TestSuite", "assert_raises"]),
   ("std.testing.suite", suiteNames),
   ("std.testing.prop", ["PropTest", "PropTestConfig", "Rng", "Strategy"]),
   ("std.testing.prop.random", ["Rng"]),
   ("std.testing.prop.runner", ["PropTest", "PropTestConfig", "Rng", "Strategy", "_PropTestError"]),
   ("std.testing.prop.strategy", ["Rng", "Strategy"]),
   ("std.testing.prop.strategy.simd_strategy", ["Rng", "Strategy", "_SIMDStrategy"]),
   ("std.testing.prop.strategy.list_strategy", ["Rng", "Strategy", "_ListStrategy"]),
   ("std.testing.prop.strategy.string_strategy", ["Rng", "Strategy", "_StringStrategy", "_CodepointStrategy"]),
   ("std.benchmark", heldBackFunctions ++ benchmarkNames),
   ("std.benchmark.benchmark", measuringNames),
   ("std.benchmark.bencher", benchNames),
   ("std.benchmark.compiler", heldBackFunctions),
   ("std.os", environmentFunctions ++ ["Pipe", "SEEK_CUR", "SEEK_END", "SEEK_SET", "chdir", "isatty", "link", "listdir", "lstat", "makedirs", "mkdir",
     "remove", "removedirs", "rmdir", "stat", "stat_result", "symlink", "unlink"]),
   ("std.os.path", ["basename", "dirname", "exists", "expanduser", "expandvars", "getsize", "is_absolute", "isdir",
     "isfile", "islink", "join", "lexists", "normpath", "realpath", "split", "split_extension", "splitroot"]),
   ("std.pathlib", ["Path", "cwd"]),
   ("std.stat", kindSources.map (·.1) ++ kindConstants.map (·.1)), ("std.tempfile", temporaryNames), ("std.time", clockFunctions)]

/-- The names that the module `std.memory` declares apart from the
declarations of the same names that every file has. -/
def memoryOwn : List Name := (packageRow packageOwn ["std", "memory"]).getD []

/-- The names that a file may import, by module: those of `modelled`, and in
every other module of the library that has one of them, or a name that every
file has, that name too. -/
def importable : List (String × List Name) :=
  let own : Std.HashSet Name := .ofList (modelled.flatMap (·.2) ++ smallNames.map (·.1) ++ "List" :: Check.preludeNames)
  let apart : Std.HashSet Name := .ofList memoryOwn
  let memory := (modelled.lookup "std.memory").getD []
  let known (x : Name) := if apart.contains x then memory.contains x else x != "std" && own.contains x
  let complex (m : String) (x : Name) := m.startsWith "std.complex" && ((packageRow packageOwn (m.splitOn ".")).getD []).contains x
  let passed := libraryTable.map fun (m, ns) => (m, (ns.splitOn " ").filter fun x => known x && !complex m x)
  (modelled.map fun (m, ns) => (m, (ns ++ (passed.lookup m).getD []).eraseDups)) ++
    passed.filter fun (m, _) => (modelled.lookup m).isNone

/-- Reads the name of a module, whose parts are joined by dots. -/
def moduleName : Nat → P String
  | 0 => fail "a module name too long"
  | n + 1 => do
    let x ← word
    if ← acceptSym "." then return x ++ "." ++ (← moduleName n) else return x

/-- Reads the names that a line imports from the module `m`, up to the `)`
that ends them if they are in parentheses. -/
def importedNames (m : String) (parens : Bool) : Nat → P Unit
  | 0 => fail "an import too long"
  | n + 1 => do
    let x ← name
    unless ((importable.lookup m).getD []).contains x do fail s!"outside the subset: an import of `{x}` from `{m}`"
    if ← atKw "as" then fail "outside the subset: an import under another name"
    if let some c := foreignImport? x then
      modify fun st => { st with constants := st.constants.filter (· != c) ++ [c] }
    if ← acceptSym "," then
      if parens then if ← acceptSym ")" then return
      importedNames m parens n
    else if parens then expectSym ")"

/-- Reads the line `from M import a, b`. -/
def importLine (n : Nat) : P Unit := do
  expectKw "from"
  let m ← moduleName n
  expectKw "import"
  importedNames m (← acceptSym "(") n
  expectNewline

/-- Whether the tokens `toks` bind the name `x`: a variable, a parameter, an
argument by its name, or a declaration. -/
def bindsName (x : Name) (toks : List Token) : Bool :=
  (toks.zip (toks.drop 1)).any fun (a, b) =>
    match a.tok, b.tok with
    | .ident w, .ident y => y == x && ["var", "ref", "for", "def", "struct", "as"].contains w
    | .ident y, .sym s => y == x && (s == ":" || s == "=")
    | _, _ => false

/-- The names that the lines `from M import a, b` of a file import. The prelude
still has `alloc` of `std.memory`, so a file that uses it imports it (#1822). -/
def importsOf (toks : List Token) : List Name :=
  let step (acc : Nat × List Name) (t : Token) : Nat × List Name :=
    match acc.1, t.tok with
    | _, .ident "from" => (1, acc.2)
    | 1, .ident "import" => (2, acc.2)
    | 2, .ident x => (2, x :: acc.2)
    | _, .newline => (0, acc.2)
    | n, _ => (n, acc.2)
  let names := (toks.foldl step (0, [])).2
  let called := (toks.zip (toks.drop 1)).any fun (a, b) =>
    a.tok == .ident "alloc" && [.sym "(", .sym "["].contains b.tok
  if called && !names.contains "alloc" && !bindsName "alloc" toks then "alloc" :: names else names

/-- The names that the lines `toks` of a file declare for the whole file, where `column` is the one at which the line
of the first token starts. What a struct or a function declares in its block is no name of the file. -/
def declaredOutside : (column : Nat) → List Token → List Name
  | _, ⟨.indent n, _⟩ :: ts => declaredOutside n ts
  | 0, ⟨.ident k, _⟩ :: ⟨.ident x, l⟩ :: ts =>
    let opens := ["def", "struct", "trait"].contains k
    -- What follows on the line of such a declaration is its own.
    (if opens || ["comptime", "as"].contains k then [x] else []) ++ declaredOutside (if opens then 1 else 0) (⟨.ident x, l⟩ :: ts)
  | n, _ :: ts => declaredOutside n ts
  | _, [] => []

/-- The declarations of the constants of the library (`writtenConstants`) that the file `toks` imports, by
`imports`, and whose names it binds inside something too. -/
def boundConstants (imports : List Name) (toks : List Token) : List Token :=
  let bound := writtenConstants.filter fun (x, _) => imports.contains x && bindsName x toks
  if bound.isEmpty then [] else
  let declared := declaredOutside 0 toks
  let line := (toks.getLast?.map (·.line)).getD 0
  (bound.filter fun (x, _) => !declared.contains x).flatMap fun (x, v) =>
    ([Tok.ident "comptime", .ident x, .sym "="] ++ v ++ [Tok.newline]).map (⟨·, line⟩)

/-- The tokens `toks` with its value for each use of a constant of
the library (`writtenConstants`) that the file imports, one of `imports`, and binds nowhere. A
field of that name stays, and so do the lines of the imports. One whose name the file also
binds is declared at its end (`boundConstants`). -/
def withConstants (imports : List Name) (toks : List Token) : List Token :=
  let toks := toks ++ boundConstants imports toks
  let known := writtenConstants.filter fun (x, _) => imports.contains x && !bindsName x toks
  if known.isEmpty then toks else
  let step (acc : Bool × Bool × List Token) (t : Token) : Bool × Bool × List Token :=
    let (inImport, afterDot, out) := acc
    let inImport := t.tok == .ident "from" || inImport && t.tok != .newline
    let used := match t.tok with
      | .ident x => if inImport || afterDot then none else known.lookup x
      | _ => none
    (inImport, t.tok == .sym ".", (used.elim [t] fun v => v.reverse.map ({ t with tok := · })) ++ out)
  (toks.foldl step (false, false, [])).2.2.reverse

/-- The tokens `toks` of a file that imports `imports`, where a type that is the
name alone of a generic type of the library, neither imported nor declared, or
has a member after it, has a name that nothing declares, as `ownName` gives one before brackets. -/
def withUnknownTypes (imports : List Name) (toks : List Token) : List Token :=
  -- The result of a function stands before a `:`, which binds nothing.
  let results := (toks.zip (.newline :: toks.map (·.tok))).filterMap fun (t, before) =>
    if before == .sym "->" then none else some t
  let unknown := importedGenerics.filter fun x =>
    !imports.contains x && toks.any (·.tok == .ident x) && !bindsName x results
  if unknown.isEmpty then toks else
  let opens (t : Tok) : Bool := [.sym ":", .sym "->", .sym "[", .sym ","].contains t
  (toks.zip ((.newline :: toks.map (·.tok)).zip ((toks.map (·.tok)).drop 1 ++ [.newline]))).map fun (t, before, after) =>
    match t.tok with
    | .ident x =>
      let alone := opens before && ![.sym "[", .sym "."].contains after || before != .sym "." && after == .sym "."
      if unknown.contains x && alone then { t with tok := .ident (x ++ " ") } else t
    | _ => t

/-- The tokens `toks` of a file, whose calls `Set(…)` make a set where the
file imports `Set`. A declaration or a member of that name stays as it is. -/
def setCalls (toks : List Token) : List Token :=
  let step (acc : Option Tok × List Token) (t : Token) : Option Tok × List Token :=
    let named := [some (.ident "def"), some (.ident "struct"), some (.sym ".")].contains acc.1
    let ts := match acc.2, t.tok with
      | p :: rest, .sym "(" =>
        if p.tok == .ident "Set" && !named then { p with tok := .ident setTypeCall } :: rest else acc.2
      | ts, _ => ts
    (ts.head?.map (·.tok), t :: ts)
  if (importsOf toks).contains "Set" then (toks.foldl step (none, [])).2.reverse else toks

/-- The names that a handler takes for a type when they stand alone: those of
the structs that the tokens `toks` declare, and those of the library, with those
that the file `imports`. -/
def structNames (imports : List Name) (toks : List Token) : List Name :=
  Check.preludeStructs ++ imports.filter (Check.importedStructs.contains ·) ++ (toks.zip (toks.drop 1)).filterMap fun
    | (⟨.ident "struct", _⟩, ⟨.ident x, _⟩) => some x
    | _ => none

/-- The type of the value of the literal `t`, if it is one. -/
def literalName? : Tok → Option Name
  | .int _ => some "Int"
  | .float _ => some "Float64"
  | .str _ => some "String"
  | .ident "True" | .ident "False" => some "Bool"
  | _ => none

/-- The names that the tokens declare as a struct or a function, and as a constant
whose value is a literal, with the type of its value. -/
def namesNoTraits : List Token → List (Name × Option Name)
  | ⟨.ident k, _⟩ :: ⟨.ident x, l⟩ :: ts =>
    if k == "struct" || k == "def" then (x, none) :: namesNoTraits ts else
    match k, ts with
    | "comptime", ⟨.sym "=", _⟩ :: v :: ⟨.newline, _⟩ :: _ =>
      ((literalName? v.tok).map fun t => (x, some t)).toList ++ namesNoTraits (⟨.ident x, l⟩ :: ts)
    | _, _ => namesNoTraits (⟨.ident x, l⟩ :: ts)
  | _ :: ts => namesNoTraits ts
  | [] => []

/-- What stands for the import of a name that the program `prog` declares
too, one of the file's `imports`: a second declaration of the name. -/
def importedTwice (prog : Program) (imports : List Name) : Option StructDecl :=
  ((prog.structs.map (·.name) ++ prog.funs.map (·.name)).find? imports.contains).map fun x =>
    { name := x, fields := [], copying := .none, fieldwiseInit := false, init := none, deinit := none, methods := [] }

/-- The small types of the library that every file has, and that a file takes in
by naming them. `InlineLevel` has a condition of its own (`withBuildImports`). -/
def namedTypes : List Name :=
  ["AddressSpace", "OriginSet"]

/-- Whether the arguments of an `@inline`, after its `(`, are all texts and names of
levels. -/
def namesLevels : List Tok → Bool
  | .sym ")" :: _ => true
  | .str _ :: .sym s :: rest | .sym "." :: .ident _ :: .sym s :: rest
  | .ident "InlineLevel" :: .sym "." :: .ident _ :: .sym s :: rest => s == ")" || s == "," && namesLevels rest
  | _ => false

/-- Whether an `@inline(e)` among the tokens computes its level: `e` is more than
texts or names of levels (`namesLevels`). -/
def computesLevel : List Tok → Bool
  | .sym "@" :: .ident "inline" :: .sym "(" :: rest => !namesLevels rest || computesLevel rest
  | _ :: rest => computesLevel rest
  | [] => false

/-- The generic types that the lines of a file, whose tokens are `toks`, import and
whose members it names without their parameters, `Set.x`. -/
def memberGenerics (toks : List Token) : List Name :=
  ("Variant" :: Check.collectionGenerics).filter fun x => (importsOf toks).contains x &&
    (toks.zip (toks.drop 1)).any fun (a, b) => a.tok == .ident x && b.tok == .sym "."

/-- The program `prog` with the names that a text of the library declares, such
as those of `std.sys`, `std.reflection` and `smallNames`, that the lines of its
file, whose tokens are `toks`, import and it does not declare, among those it
imports. A call of `debug_assert` or `breakpoint` needs no import, and an import
without a call says nothing of them. Nor does `InlineLevel` need one, which is
among them where a file does more with it than name a level in a decorator or
assign to the name, or the types of `namedTypes`, nor `CallingConvention`, which is there where an
`abi(…)` computes one or a file names it elsewhere. -/
def withBuildImports (toks : List Token) (prog : Program) : Program :=
  let imports := importsOf toks
  let prelude := ["debug_assert", "breakpoint"]
  let everywhere := prelude.filter fun x =>
    (toks.zip (toks.drop 1)).any fun (a, b) => a.tok == .ident x && (b.tok == .sym "(" || b.tok == .sym "[")
  let given := computesLevel (toks.map (·.tok))
  let levels := given || (toks.zip ((toks.drop 1).zip (toks.drop 2))).any fun (a, b, c) =>
    c.tok == .ident "InlineLevel" && a.tok != .ident "inline" && !(b.tok matches .newline | .indent _ | .dedent)
  let computed := prog.decorators.any (·.2.any fun d => d.name == abiDecorator && (d.args.getD []).any (· matches .value _))
  let conventions := computed || (toks.zip ((toks.drop 1).zip (toks.drop 2))).any fun (a, b, c) =>
    c.tok == .ident "CallingConvention" && !(a.tok == .ident "abi" && b.tok == .sym "(")
  let named := namedTypes.filter fun x => (toks.zip (toks.drop 1)).any fun (a, b) => b.tok == .ident x && a.tok != .sym "."
  let everywhere := (if levels then ["InlineLevel"] else []) ++ named ++ (if conventions then ["CallingConvention"] else []) ++ everywhere
  -- What a call of `get_function_name` or `get_linkage_name` stands for uses `reflect_fn`.
  let imports := if (imports.contains "get_function_name" || imports.contains "get_linkage_name") &&
    toks.any (·.tok == .ident "reflect_fn") then "reflect_fn" :: imports else imports
  let used := ("Reflected" :: "reflect_fn" :: buildFunctions ++ machineFunctions ++ smallNames.map (·.1) ++ helperNames ++ memberGenerics toks).filter fun x =>
    (imports.contains x && !prelude.contains x || everywhere.contains x && !prog.constants.any (·.name == x)) && !prog.structs.any (·.name == x) && !prog.funs.any (·.name == x)
  { prog with imported := prog.imported ++ used }

/-- The names of these types that a program needs whose file imports the names
`imports` and declares those that `declared` says: all, since the text of a type
says what it may do, or none. -/
def opaqueImports (imports : List Name) (declared : Name → Bool) : List Name :=
  let names := (opaqueNames.map (·.1)).filter (!declared ·)
  if names.any imports.contains then names else []

end MojoGrimoire.Parse
