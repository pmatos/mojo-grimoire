import MojoGrimoire.Core.Conventions
import MojoGrimoire.Core.HelperNames
import MojoGrimoire.Print.Function
import MojoGrimoire.Print.LockTypes
import MojoGrimoire.Print.Printable
import MojoGrimoire.Parse.Generics
import MojoGrimoire.Core.StaticMethods

/-!
The printer: from a program of the core calculus, as the parser reads it,
back to the text of a `.mojo` file (#499). Generated programs are values of
`Program`; the printer writes them out so that the compiler can run them.

Its domain is the programs that `MojoGrimoire.Parse.parseRaw` gives, before
inference and elaboration. On every program of that domain the round trip
holds: `parseRaw (Program.print p)` reads `p` back, up to the destructor
declarations that a program built by hand leaves implicit, which the
printed text fills in with the canonical ones (`roundTrips`). The build
checks it on every program of `tests/` that the parser reads
(`MojoGrimoireSuite`) and on every generated program. Outside the domain
lie:

- the constructs that only elaboration inserts, `withDrops`, `temp`, `drop`
  and `dropIfPresent` (`Program.printable` says a program has none), and
  those that only inference makes: the operator `truth`, a callee of a
  struct's method (`methodCallee`), and the hidden types of `hiddenTy`.
  The printer writes `withDrops` and `temp` as the expression they hold,
  and `drop p` and `dropIfPresent p` as a `pass` that names them in a
  comment, so that an elaborated program still prints, but none parses back;
- forms the parser never builds, such as `-` applied to an integer literal
  (the parser reads `-1` as the literal), an empty block,
  a name that is a keyword, the type
  `String`, an order of declarations that does not number each kind in
  the order of the text (`Program.order`), or a `TrivialRegisterPassable`
  struct that is not implicitly copyable.

The printer puts parentheses only where the grammar needs them, by the
precedence of `MojoGrimoire.Parse.expr`, loosest first: `or`, `and`, `not`,
comparisons, two of which in a row are a chain, `+` and `-`, `*`, `//` and `%`,
unary `-` and `~`, and the postfix forms. An operator’s operand `p^` is
parenthesized, since `p^` before an operand is XOR. A statement that
begins with `-` or `not` is parenthesized too, as is a string literal
which on a line of its own would be a docstring. String literals use
double quotes with backslashes before embedded double quotes and
backslashes, and escapes for line breaks and other control characters
(#1009).
-/

namespace MojoGrimoire.Print

open MojoGrimoire.Core MojoGrimoire.Parse

/-- The conformances of a struct that give how its values are copied. -/
def copyingText : Copying → String
  | .none => ""
  | .explicit => "(Copyable)"
  | .implicit => "(ImplicitlyCopyable)"

/-- The conformances of the struct `sd`: the traits it declares, in their
order, and then those that hold under a condition, `conditions`; or, for a
struct that records none, the one its copying and
`TrivialRegisterPassable` give. -/
def conformanceText (sd : StructDecl) (conditions : List (Name × Expr) := []) : String :=
  let names := sd.conformances.map spelledText ++ conditions.map fun (k, c) => k ++ " where " ++ exprText 0 c
  if !names.isEmpty then "(" ++ ", ".intercalate names ++ ")"
  else if sd.registerPassable then "(TrivialRegisterPassable)" else copyingText sd.copying

/-- The default values and the markers of the parameters of the declaration
of `prog` that the name `key` stands for, the `i`th of its name. -/
def paramExtras (prog : Program) (key : Name) (i : Nat) : List (Name × Expr) × Markers :=
  let key := overloadName key i
  ((prog.defaults.lookup key).getD [], (prog.markers.lookup key).getD {})

/-- The number of the declarations `ds` before the `i`th that have the name
of the `i`th. -/
def earlierNamed (ds : List FunDecl) (i : Nat) : Nat :=
  (ds.take i).countP fun fd => some fd.name == ds[i]?.map (·.name)

/-- The cases of the type named `s`, if it has any. -/
def casesOf (prog : Program) (s : Name) : List (Name × Bool) :=
  ((prog.cases.find? (·.name == s)).map (·.cases)).getD []

/-- The text of the `k`th case of `sd`, which the static method `fd` makes. -/
def caseDeclText (prog : Program) (sd : StructDecl) (k : Nat) (fd : FunDecl) : String :=
  let parens := (casesOf prog sd.name)[k]?.any (·.2)
  let values := (fd.params.zip (heldBy? fd.body)).zipIdx.map fun ((p, held), i) =>
    let typed := (if p.name == payloadName (i + 1) then "" else p.name ++ ": ") ++ tyText p.ty
    let given : Expr → String
      | .transfer _ => typed
      | .call "$set" [_, e] => typed ++ " = " ++ exprText 0 e
      | e => exprText 0 e
    match held with
    | .call "$var" [e] => "var " ++ given e
    | .call "$ref" [e] => "ref " ++ given e
    | e => given e
  "case " ++ fd.name ++ (if parens then "(" ++ ", ".intercalate values ++ ")" else "")

/-- The method `fd` of the trait `k` with no type for its `self`, which the name of the
trait does not give. -/
def selfUntyped (k : Name) (fd : FunDecl) : FunDecl :=
  { fd with params := fd.params.map fun p =>
      if p.name == "self" && p.ty == .struct k then { p with ty := .unknown } else p }

/-- The lines of a member of the struct `sd`. Its `__init__` comes after
the ones it replaces, so that the parser keeps it, and its destructor
prints each declaration it makes, `__deinit__` or `__del__`, or else
`__deinit__(deinit self)` with the body it records. A
method has the signature that the program `prog` records for it
(`signatureOf`), a static method follows `@staticmethod`, an initializer
that is a conversion `@implicit`, each its other decorators, and the
parameters have the default values and the markers that `prog` records
(`paramExtras`). -/
def memberLines (prog : Program) (sd : StructDecl) : Member → List String
  | .field i => match sd.fields[i]? with
    | some (f, t) => line 1 ("var " ++ f ++ ": " ++ tyText t)
    | none => []
  | .init => (sd.earlierInits ++ sd.init.toList).zipIdx.flatMap fun (fd, i) =>
      (if sd.implicitInits.contains i then line 1 "@implicit" else []) ++
        decoratedLines prog 1 (sd.name ++ ".__init__") i
          (funLines 1 fd (signatureOf prog (signatureKey sd.name "__init__" i))
            (paramExtras prog (sd.name ++ ".__init__") i))
  | .deinit => match sd.deinit with
    | some body =>
      let decls := if sd.deinitDecls.isEmpty then [deinitDecl sd.name body] else sd.deinitDecls
      decls.zipIdx.flatMap fun (fd, i) =>
        decoratedLines prog 1 (sd.name ++ "." ++ fd.name) (earlierNamed decls i)
          (funLines 1 fd (signatureOf prog (signatureKey sd.name "__deinit__" i)))
    | none => []
  | .method i => match sd.methods[i]? with
    | some fd =>
      if isMakerBody fd.body then
        let k := (sd.methods.take i).countP (isMakerBody ·.body)
        decoratedLines prog 1 (caseKey sd.name k) 0 (line 1 (caseDeclText prog sd k fd)) else
      let earlier := earlierNamed sd.methods i
      let sig := signatureOf prog (signatureKey sd.name fd.name earlier)
      let ds := paramExtras prog (sd.name ++ "." ++ fd.name) earlier
      (if sd.staticAt i && !(casesOf prog sd.name).any (·.1 == fd.name) then line 1 "@staticmethod" else []) ++
      decoratedLines prog 1 (sd.name ++ "." ++ fd.name) earlier
        -- A default method may have the name of a requirement, whose body is empty.
        (if sd.trait then
          let ls := funLines 1 (selfUntyped sd.name fd) sig ds
          if sd.requires fd then ls.take 1 ++ line 2 "..." else ls
        else funLines 1 fd sig ds)
    | none => []

/-- The imports of the names of `std.sys` and `std.reflection` that `prog`
imports, one text for each module that declares them, and of each of its names
of `smallNames` but the two functions that every file has. -/
def buildImports (prog : Program) : List (List String) :=
  let used := prog.imported.filter (buildFunctions ++ machineFunctions).contains
  let small := smallNames.filter fun (x, _) => prog.imported.contains x && !["debug_assert", "breakpoint"].contains x
  ((used.map questionModule).eraseDups.map fun m =>
    [s!"from {m} import " ++ ", ".intercalate (used.filter (questionModule · == m))]) ++
    (["Reflected", "reflect_fn"].filter prog.imported.contains).map (["from std.reflection import " ++ ·]) ++
    small.map fun (x, m) => [s!"from {m} import {x}"]

/-- The imports of the names that `prog` imports of `std.itertools`, of test
suites, of the functions that hold a value back and of property tests, each as one text. -/
def helperImports (prog : Program) : List (List String) :=
  [("std.itertools", iterationFunctions), ("std.testing.suite", suiteNames), ("std.testing", ["assert_raises"]),
    ("std.benchmark", heldBackFunctions ++ benchmarkNames), ("std.testing.prop", ["PropTest", "PropTestConfig", "Rng", "Strategy"]),
    ("std.testing.prop.runner", ["_PropTestError"]), ("std.testing.prop.strategy.simd_strategy", ["_SIMDStrategy"]),
    ("std.testing.prop.strategy.list_strategy", ["_ListStrategy"]),
    ("std.testing.prop.strategy.string_strategy", ["_StringStrategy", "_CodepointStrategy"])].filterMap fun (m, names) =>
      let used := prog.imported.filter names.contains
      if used.isEmpty then none else some ["from " ++ m ++ " import " ++ ", ".intercalate used]

/-- Whether the text `s` has the name of the generic type `g` with no brackets
after it, which leaves its parameters open, and no call. A blank after such a name marks one
that is not imported (`MojoGrimoire.Parse.withUnknownTypes`). -/
def namedAlone (g : Name) (s : String) : Bool :=
  let word (c : Char) := c.isAlphanum || c == '_'
  let parts := s.splitOn g
  (parts.zip (parts.drop 1)).any fun (before, after) =>
    !(before.toList.getLast?.any fun c => word c || c == '.') && !(after.toList.head?.any fun c => word c || c == '[' || c == '(') &&
      (!after.startsWith " " || after.startsWith " =")

/-- The texts `decls` of the declarations of the program `prog`, after the
imports of `helperImports` and of the generic types of the library that they
use: apply, or call as the callee beside its name. So do the other types of the library
that a handler names. A type that the program declares needs none. -/
def withGenericImports (prog : Program) (decls : List (List String)) : List (List String) :=
  let decls := helperImports prog ++ decls
  let text := "\n".intercalate decls.flatten
  let calls (f : Name) : Bool := mapFuns prog (FunDecl.mapIn id fun
    | .call c args => .call (if c == f then "" else c) args
    | e => e) != prog
  -- A function that names the type where a variable stands does not import it.
  let unknown (g : Name) : Bool := mapFuns prog (FunDecl.mapIn id fun
    | .place (.var x) => .place (.var (if x == g then "" else x))
    | .method (.var x) m args => .method (.var (if x == g then "" else x)) m args
    | e => e) != prog
  let used := [("Set", setTypeCall, "std.collections"), ("DictEntry", "$DictEntry", "std.collections.dict"),
    ("StringDict", "$StringDict", "std.collections"),
    ("Variant", typeMissing, "std.utils"), ("StaticTuple", "$StaticTuple", "std.utils"),
    ("IndexList", "$IndexList", "std.utils"), ("Index", asIndexCall, "std.utils"),
    ("Counter", counterCall, "std.collections"), ("Deque", dequeCall, "std.collections"),
    ("LinkedList", linkedListCall, "std.collections"), ("BinaryHeap", "$BinaryHeap", "std.collections"), ("BitSet", "$BitSet", "std.collections"), ("CountTuple", "$CountTuple", "std.collections.counter")].filter
    fun (g, f, _) => !prog.structs.any (·.name == g) && (prog.imported.contains g || Parse.appliesIn g text || (namedAlone g text && !unknown g) || calls f || calls (noMatchName g) || g == "Deque" && calls heldDequeCall)
  let catches (g : Name) : Bool := mapFuns prog (FunDecl.mapIn id fun
    | .call "$except" ts => .call (if (operandTypes ts).contains (.struct g) then "" else "$except") ts
    | e => e) != prog
  let caught := [("EmptyDictError", "std.collections.dict"), ("IOError", "std.io"), ("Path", "std.pathlib")].filter
    fun (g, _) => !prog.structs.any (·.name == g) && catches g
  (used.map fun (g, _, m) => [s!"from {m} import {g}"]) ++ (caught.map fun (g, m) => [s!"from {m} import {g}"]) ++ decls

/-- The lines of the struct `sd`, its members in the order `ms`, or of the
trait it stands for. One with no members holds `pass`. -/
def structLines (prog : Program) (sd : StructDecl) (ms : List Member) : List String :=
  let sig := signatureOf prog sd.name
  let implicit := sd.implicitInits.contains (sd.earlierInits.length + sd.init.toList.length)
  let header := (if implicit then ["@fieldwise_init(\"implicit\")"]
      else if sd.fieldwiseInit then ["@fieldwise_init"] else []) ++
    [(if sd.trait then "trait " else match prog.cases.find? (·.name == sd.name) with
        | some t => if t.union then "union " else "enum "
        | none => "struct ") ++ sd.name ++ bracketsText sig ++
      (if sd.trait && !sd.conformances.isEmpty then "(" ++ ", ".intercalate (sd.conformances.map spelledText) ++ ")"
        else if sd.trait then "" else conformanceText sd sig.conditions) ++ claimsText sig ++ ":"]
  let consts (k : Nat) := (constTexts prog sd.name k ms.length).flatten.flatMap (line 1)
  let body := (ms.zipIdx.flatMap fun (m, k) => consts k ++ memberLines prog sd m) ++ consts ms.length
  decoratorLines prog 0 sd.name ++ header ++ (if body.isEmpty then line 1 "pass" else body)

/-- The struct `sd`, whose members name the type of a value of it by `Self`: with
the struct's name, the origins alone would leave its other parameters open. -/
def selfNamed (prog : Program) (sd : StructDecl) : StructDecl :=
  let os := structOrigins prog sd.name
  if os.isEmpty then sd else
  let own := heldName sd.name <| os.map fun p =>
    let o := openRoot ("Self." ++ p.name)
    ((originBound? ("Self." ++ p.name) p.bounds).getD .inferred, .parts [⟨o, []⟩])
  let named := FunDecl.mapIn (Ty.renameStruct own "Self") id
  { sd with init := sd.init.map named, methods := sd.methods.map named, replacedInits := sd.replacedInits.map named }

/-- The text of a program: its imports and its declarations in the order of
`Program.declOrder`, a blank line between two, and a line break at the end. A
constant stands where the program records it. -/
def _root_.MojoGrimoire.Core.Program.print (prog : Program) : String :=
  let prog := withConventions (fun raises a => .abi ("$" ++ raisingText raises ++ " abi(" ++ decoratorArgText a ++ ")")) (withOriginParams (withLockTypes prog))
  let prog := { prog with structs := prog.structs.map (selfNamed prog) }
  let text : Decl → List String
    | .func i => (prog.funs[i]?).toList.flatMap fun fd =>
      let earlier := earlierNamed prog.funs i
      decoratedLines prog 0 fd.name earlier
        (funLines 0 fd (signatureOf prog (signatureKey none fd.name earlier)) (paramExtras prog fd.name earlier))
    | .struct i ms => (prog.structs[i]?).toList.flatMap (structLines prog · ms)
  let order := prog.declOrder
  let decls := withGenericImports prog <| buildImports prog ++ (order.zipIdx.flatMap fun (d, k) => (constTexts prog none k order.length).map (·.flatMap (line 0)) ++ [text d]) ++
    (constTexts prog none order.length order.length).map (·.flatMap (line 0))
  "\n\n".intercalate (importLines prog ++ decls.map ("\n".intercalate ·)) ++ "\n"

/-- A struct with a destructor body and no recorded declaration gets the
canonical one, `__deinit__(deinit self)`, which is the text its printer
writes and its parser reads back. A parsed struct records every
declaration; a program built by hand leaves them empty. -/
def _root_.MojoGrimoire.Core.StructDecl.canonicalDeinitDecls (sd : StructDecl) : StructDecl :=
  match sd.deinit with
  | some body => if sd.deinitDecls.isEmpty then
      { sd with replacedInits := sd.replacedInits ++ [deinitDecl sd.name body] } else sd
  | none => sd

/-- The program with each struct's destructor declarations filled in
(`StructDecl.canonicalDeinitDecls`), which tells two programs apart up to
those they leave implicit. -/
def _root_.MojoGrimoire.Core.Program.canonicalDeinitDecls (prog : Program) : Program :=
  { prog with structs := prog.structs.map StructDecl.canonicalDeinitDecls }

/-- Whether the program `prog` comes back from its text: the parser reads
`prog.print` as `prog` itself, up to the destructor declarations a program
it is built by hand leaves implicit. -/
def _root_.MojoGrimoire.Core.Program.roundTrips (prog : Program) : Bool :=
  match parseRaw prog.print with
  | .ok prog' => prog'.canonicalDeinitDecls == prog.canonicalDeinitDecls
  | .error _ => false

end MojoGrimoire.Print
