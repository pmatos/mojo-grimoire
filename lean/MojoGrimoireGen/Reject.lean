import MojoGrimoireGen.Changes
import MojoGrimoireGen.Closures
import MojoGrimoireGen.Full.Tuples
import MojoGrimoire.Core.Slice
import MojoGrimoire.Comptime.Program
import MojoGrimoire.Comptime.Symbolic
import MojoGrimoire.Parse.WithForm

/-!
Rejected programs (#503): for each class of rejection that
`tests/conformance/diagnostics.json` maps the compiler's errors to, a
mutation of an accepted generated program that validation rejects with
that class. A mutation changes a declaration of the program where one
fits, a struct, a function or its body, and otherwise adds to it: a few
statements at the end of `main`, which may use the program's structs and
functions, or a declaration of its own when the program has none that
fits. Every class of the file is reached:

- `duplicate`, `typeMismatch`, `invalidType`, `unknownVariable`, `unknownAttribute`,
  `notAList`, `noMatchingMethod`, `violatedConstraint`, `implicitCopy`,
  `uninitializedUse`, `invalidatedReference`, `transferFromElement`,
  `negativeIndex`, `constantIndexOutOfBounds`, `ambiguousStringLength`,
  `ambiguousStringIndex` and `ambiguousStringSlice` by statements at the
  end of `main`;
- `arityMismatch`, `unexpectedKeyword`, `immutablePlace` and
  `argumentExclusivity` by a call of one of the program's functions, with
  an argument left out, one given by a keyword of no parameter, a literal
  passed for its `mut h`, or `h` passed for its `ref` parameter of type
  `Int` too, and
  `ambiguousCall` by two functions of their own, one of a `List[Int]` and
  one of an `Array[Int, 2]`, called with `[1, 2]`, which fits both;
- `missingReturn`, `escapingReference` and `transferFromBorrowed` by a
  change of the body of a function that returns a value, returns a
  reference, or takes a `read` struct or list, and `invalidReturn` by a `return` of the `out` result by
  name;
- `uninitializedAtExit` by an `__init__` that leaves a field without a
  value, `notAMethod` by a free function named `__init__`, `noMain` by
  the program without its `main`, and `notInLoop` by a function whose
  body is a `break`;
- `recursiveStruct`, `uncopyableField`, `traitConformance`,
  `notCopyable`, `notPrintable`, `missingMethod`, `valueAsType`,
  `noMatchingInit` and `partiallyDestroyed` by a struct that holds itself,
  a copyable struct with a field that is not, a `TrivialRegisterPassable`
  struct with a list field, or a use of one of the program's structs that
  it does not allow;
- `notMovable` and `missingExplicitDestruction` by a generic function
  whose type parameter's bound is only `Writable`, that returns its `var`
  parameter with `^` or leaves it;
- `consumingManager` by a `with` on a struct of its own;
- `unprovenConstraint`, `notMaterializable`, `failedEvaluation`,
  `transferFromConstant` and `invalidParameter` by compile-time code of its
  own (`comptimeCode`);
- `invalidDecorator` and `inlinedRecursion` by a function with a decorator
  (`decorated`);
- `invalidCapture` and `notCaptured` by a closure.

The names a mutation adds start with `m`, which no generated name does.
-/

namespace MojoGrimoireGen.Reject

open MojoGrimoire MojoGrimoire.Core MojoGrimoire.Parse

/-- A value of the type `t`: a literal, an empty list or `Optional`, or a
construction or a tuple of such values, `fuel` types deep. -/
def valueOf (prog : Program) (t : Ty) : Nat → Expr
  | 0 => .int 0
  | fuel + 1 => match t with
    | .int => .int 0
    | .num n => .call n.name [.int 0]
    | .bool => .bool false
    | .string => .call "String" [.str ""]
    | .list u => .list (.list u) []
    | .struct s => match prog.structs.find? (·.name == s) with
      | some sd => .call s (sd.fields.map fun (_, ft) => valueOf prog ft fuel)
      | none => .int 0
    | t => match Full.elemTys? t with
      | some ts => Full.tupleLit (ts.map fun et => valueOf prog et fuel)
      | none => if (Full.heldTy? t).isSome then .list t [] else .int 0

/-- A value of the type `t`. -/
def value (prog : Program) (t : Ty) : Expr := valueOf prog t (2 * prog.structs.length + 3)

/-- `prog` with the struct `sd` added after its own. -/
def addStruct (prog : Program) (sd : StructDecl) : Program :=
  reorder { prog with structs := prog.structs ++ [sd] }

/-- A `@fieldwise_init` struct of the fields `fields`, copied as `c`. -/
def plainStruct (name : Name) (fields : List (Name × Ty)) (c : Copying := .none) : StructDecl :=
  { name, fields, copying := c, fieldwiseInit := true, init := none, deinit := none, methods := [],
    conformances := copyingTraits c }

/-- `prog` with the function `f` changed by `g`. -/
def changeFun (prog : Program) (f : Name) (g : FunDecl → FunDecl) : Program :=
  { prog with funs := prog.funs.map fun fd => if fd.name == f then g fd else fd }

/-- The structs of the program, without its traits. -/
def structsOf (prog : Program) : List StructDecl := prog.structs.filter (!·.trait)

/-- A struct of the program that `p` holds for, or else the struct `M0`
of one `Int` field, added to it: the struct's name, and the program. -/
def structWhere (prog : Program) (p : StructDecl → Bool) : Name × Program :=
  match (structsOf prog).find? p with
  | some sd => (sd.name, prog)
  | none => ("M0", addStruct prog (plainStruct "M0" [("a", .int)]))

/-- A call of `fd` from the end of `main`, as a statement: the locals that
its `mut` and `ref` arguments need, and the call with the arguments
changed by `change`. -/
def callOf (prog : Program) (fd : FunDecl) (change : List Expr → List Expr) : List Stmt :=
  let parts := (fd.params.zip (List.range fd.params.length)).map fun (p, j) =>
    if p.name == accName then ([], Expr.place acc)
    else match p.conv with
      | .mutable | .ref =>
        let x := s!"ma{j}"
        ([Stmt.decl x p.ty (some (value prog p.ty))], Expr.place (.var x))
      | _ => ([], value prog p.ty)
  let call := Expr.call fd.name (change (parts.map (·.2)))
  parts.flatMap (·.1) ++ [if fd.result == .noneType then .expr call else .discard call]

/-- The functions of the program but `main` and the generic ones, whose
parameters may be of no type that has a value. -/
def funsOf (prog : Program) : List FunDecl :=
  prog.funs.filter fun fd => fd.name != "main" && (prog.generics.lookup fd.name).isNone

/-- `var x: List[Int] = [1]`. -/
def oneList (x : Name) : Stmt := .decl x (.list .int) (some (.list .unknown [.int 1]))

/-- `x[k]`. -/
def elemOf (x : Name) (k : Expr) : Expr := .place (.index (.var x) k)

/-- `var m0 = [List[Int]()]`, an array of lists. -/
def arrayOfLists : Stmt := .decl "m0" .unknown (some (.list .unknown [.list (.list .int) []]))

/-- The statements that make `main` rejected with each class, given the
program. -/
def inMain : List (String × (Program → Program)) := [
  ("duplicate", fun p => atEnd p [.decl "m0" .int (some (.int 0)), .decl "m0" .int (some (.int 0))]),
  ("typeMismatch", fun p => atEnd p [.decl "m0" .int (some (.bool true))]),
  ("invalidType", fun p => atEnd p [.decl "m0" .unknown (some (.list .unknown []))]),
  ("unknownVariable", fun p => atEnd p [.print [.place (.var "m0")]]),
  ("unknownAttribute", fun p =>
    atEnd p [.decl "m0" .int (some (.int 0)), .print [.place (.field (.var "m0") "m1")]]),
  ("notAList", fun p => atEnd p [.decl "m0" .bool (some (.bool true)), .print [elemOf "m0" (.int 0)]]),
  ("noMatchingMethod", fun p => atEnd p [oneList "m0", .print [elemOf "m0" (.bool true)]]),
  ("ambiguousStringLength", fun p => atEnd p [.print [.call "len" [.call "String" [.int 1]]]]),
  ("ambiguousStringIndex", fun p =>
    atEnd p [.decl "m0" .unknown (some (.call "String" [.int 1])), .print [elemOf "m0" (.int 0)]]),
  ("ambiguousStringSlice", fun p =>
    let slice : Slice := ⟨.absent, .given, .absent⟩
    atEnd p [.decl "m0" .unknown (some (.call "String" [.int 1])), .print [.method (.var "m0") slice.name [.int 1]]]),
  ("violatedConstraint", fun p =>
    atEnd p [arrayOfLists, .print [.binary .lt (.place (.var "m0")) (.place (.var "m0"))]]),
  ("implicitCopy", fun p => atEnd p [oneList "m0", .decl "m1" .unknown (some (.place (.var "m0"))),
    .decl "m2" .unknown (some (.transfer (.var "m0")))]),
  ("uninitializedUse", fun p => atEnd p [oneList "m0", .decl "m1" .unknown (some (.transfer (.var "m0"))),
    .print [.call "len" [.place (.var "m0")]]]),
  ("invalidatedReference", fun p => atEnd p [oneList "m0", .refDecl "m1" (elemOf "m0" (.int 0)),
    .expr (.method (.var "m0") "append" [.int 2]), .print [.place (.var "m1")]]),
  ("transferFromElement", fun p =>
    atEnd p [arrayOfLists, .decl "m1" .unknown (some (.transfer (.index (.var "m0") (.int 0))))]),
  ("negativeIndex", fun p => atEnd p [oneList "m0", .print [elemOf "m0" (.int (-1))]]),
  ("constantIndexOutOfBounds", fun p =>
    atEnd p [.decl "m0" .unknown (some (.list .unknown [.int 1, .int 2])), .print [elemOf "m0" (.int 5)]])]

/-- The calls of the program's functions that make it rejected with each
class, or with a function of its own when it has none that fits. -/
def calls : List (String × (Program → Program)) := [
  ("arityMismatch", fun p => match funsOf p with
    | fd :: _ => atEnd p (callOf p fd (·.dropLast))
    | [] => atEnd (addFun p ⟨"mf", [⟨.read, "a", .int⟩], .noneType, [.pass], none, false⟩) [.expr (.call "mf" [])]),
  ("unexpectedKeyword", fun p => match funsOf p with
    | fd :: _ => atEnd p (callOf p fd (· ++ [keywordArg "mk" (.int 0)]))
    | [] => atEnd (addFun p ⟨"mf", [], .noneType, [.pass], none, false⟩)
      [.expr (.call "mf" [keywordArg "mk" (.int 0)])]),
  ("immutablePlace", fun p => match funsOf p with
    | fd :: _ => atEnd p (callOf p fd fun args => args.dropLast ++ [.int 0])
    | [] => addFun p ⟨"mf", [⟨.read, "a", .int⟩], .noneType, [.assign (.var "a") (.int 1)], none, false⟩),
  ("argumentExclusivity", fun p => match (funsOf p).find? fun fd => fd.origin.isSome && fd.result == .int with
    | some fd => atEnd p (callOf p fd fun args => .place acc :: args.drop 1)
    | none =>
      atEnd (addFun p ⟨"mf", [⟨.mutable, "a", .int⟩, ⟨.mutable, "b", .int⟩], .noneType, [.pass], none, false⟩)
        [.expr (.call "mf" [.place acc, .place acc])]),
  ("ambiguousCall", fun p =>
    let mf (t : Ty) (k : Int) : FunDecl := ⟨"mf", [⟨.read, "a", t⟩], .int, [.ret (some (.int k))], none, false⟩
    atEnd (addFun (addFun p (mf (.list .int) 1)) (mf (.array .int 2) 2))
      [.print [.call "mf" [.list .unknown [.int 1, .int 2]]]])]

/-- `fd` without the `return` that ends it. -/
def dropReturn (fd : FunDecl) : FunDecl :=
  { fd with body := match fd.body.getLast? with
    | some (.ret _) => fd.body.dropLast
    | _ => fd.body }

/-- The changes of the program's functions that make it rejected with each
class, or functions of its own when it has none that fits. -/
def bodies : List (String × (Program → Program)) := [
  ("notAMethod", fun p => addFun p ⟨"__init__", [⟨.out, "a", .int⟩], .noneType, [.pass], none, false⟩),
  ("notInLoop", fun p => addFun p ⟨"mf", [], .noneType, [.loopExit .breakLoop], none, false⟩),
  ("unsupportedBoundMethod", fun p => addFun p ⟨"mf", [⟨.read, "a", .list .int⟩], .noneType,
    [.expr (.place (.field (.var "a") "index"))], none, false⟩),
  ("raisingCall", fun p => addFun p ⟨"mf", [], .noneType, [.expr (.call "$raise" [.int 1])], none, false⟩),
  ("invalidConvention", fun p => addFun p ⟨"mf", [⟨.deinit, "a", .int⟩], .noneType, [.pass], none, false⟩),
  ("noMain", fun p => reorder { p with funs := p.funs.filter (·.name != "main") }),
  ("invalidSelf", fun p =>
    addStruct p { plainStruct "M1" [("a", .int)] with
      methods := [⟨"mm", [⟨.read, "a", .int⟩], .noneType, [.pass], none, false⟩] }),
  ("invalidReturn", fun p => addFun p ⟨"mf", [⟨.out, "r", .int⟩], .noneType,
    [.ret (some (.place (.var "r")))], none, false⟩),
  ("consumingManager", fun p =>
    atEnd (addStruct p { plainStruct "M1" [("a", .int)] with
      methods := [⟨"__enter__", [⟨.owned, "self", .struct "M1"⟩], .int, [.ret (some (.int 1))], none, false⟩,
        ⟨"__exit__", [⟨.read, "self", .struct "M1"⟩], .noneType, [.pass], none, false⟩] })
      (let held := heldManager (.call "M1" [.int 0])
      [withForm held (bindEntered none (enterCall held.2)) [.pass]])),
  ("missingReturn", fun p => match (funsOf p).find? (·.result != .noneType) with
    | some fd => changeFun p fd.name dropReturn
    | none => addFun p ⟨"mf", [], .int, [.pass], none, false⟩),
  ("escapingReference", fun p => match (funsOf p).find? (·.origin.isSome) with
    | some fd => changeFun p fd.name fun fd =>
      { dropReturn fd with
        body := (dropReturn fd).body ++
          [.decl "m0" fd.result (some (value p fd.result)), .ret (some (.place (.var "m0")))] }
    | none => addFun p ⟨"mf", [⟨.ref, "a", .int⟩], .int,
      [.decl "m0" .int (some (.int 0)), .ret (some (.place (.var "m0")))], some ["a"], false⟩),
  ("transferFromBorrowed", fun p =>
    let borrowed (fd : FunDecl) := fd.params.find? fun q =>
      q.conv == .read && (q.ty matches .struct _ || q.ty matches .list _)
    match (funsOf p).findSome? fun fd => (borrowed fd).map (fd, ·) with
    | some (fd, q) => changeFun p fd.name fun fd =>
      { fd with body := .decl "m0" .unknown (some (.transfer (.var q.name))) :: fd.body }
    | none => addFun p ⟨"mf", [⟨.read, "a", .list .int⟩], .noneType,
      [.decl "m0" .unknown (some (.transfer (.var "a")))], none, false⟩),
  ("uninitializedAtExit", fun p => match p.structs.find? (·.init.isSome) with
    | some sd => { p with structs := p.structs.map fun s =>
        if s.name == sd.name then
          { s with init := s.init.map fun i =>
            { i with body := match i.body.dropLast with | [] => [.pass] | b => b } }
        else s }
    | none => addFun p ⟨"mf", [⟨.mutable, "a", .list .int⟩], .noneType,
      [.decl "m0" .unknown (some (.transfer (.var "a")))], none, false⟩)]

/-- `prog` with the generic function `fd`, whose one type parameter `T`
has the bound `k`, added before `main`. -/
def addGeneric (prog : Program) (fd : FunDecl) (k : Name) : Program :=
  let p := addFun prog fd
  { p with generics := p.generics ++ [(fd.name, [("T", [k])])] }

/-- The generic functions whose bodies make the program rejected with each
class. -/
def generics : List (String × (Program → Program)) := [
  ("notMovable", fun p => addGeneric p ⟨"mf", [⟨.owned, "a", .struct "T"⟩], .struct "T",
    [.ret (some (.transfer (.var "a")))], none, false⟩ "Writable"),
  ("missingExplicitDestruction", fun p => addGeneric p
    ⟨"mf", [⟨.owned, "a", .struct "T"⟩], .noneType, [.pass], none, false⟩ "Writable")]

/-- The structs, and uses of them, that make the program rejected with
each class. -/
def structs : List (String × (Program → Program)) := [
  ("recursiveStruct", fun p => addStruct p (plainStruct "M1" [("a", .struct "M1")])),
  ("uncopyableField", fun p => match (structsOf p).find? (·.copying == .none) with
    | some sd => addStruct p (plainStruct "M1" [("a", .struct sd.name)] .explicit)
    | none => addStruct p (plainStruct "M1" [("a", .list .int)] .implicit)),
  ("traitConformance", fun p =>
    addStruct p { plainStruct "M1" [("a", .list .int)] .implicit with
      registerPassable := true, conformances := ["TrivialRegisterPassable"] }),
  ("notCopyable", fun p =>
    let (s, p) := structWhere p (·.copying == .none)
    atEnd p [.decl "m0" .unknown (some (value p (.struct s))), .decl "m1" .unknown (some (.copy (.var "m0")))]),
  ("notPrintable", fun p =>
    let (s, p) := structWhere p (!·.conformances.contains "Writable")
    atEnd p [.print [value p (.struct s)]]),
  ("missingMethod", fun p =>
    let (s, p) := structWhere p fun _ => true
    atEnd p [.decl "m0" .unknown (some (value p (.struct s))),
      .decl "m1" .unknown (some (.binary .add (.place (.var "m0")) (.place (.var "m0"))))]),
  ("valueAsType", fun p =>
    let (s, p) := structWhere p fun _ => true
    atEnd p [.decl s .int (some (.int 0)), .decl "m1" (.struct s) none]),
  ("noMatchingInit", fun p =>
    let (s, p) := structWhere p fun _ => true
    match value p (.struct s) with
    | .call c args => atEnd p [.decl "m0" .unknown (some (.call c (args ++ [.int 0])))]
    | e => atEnd p [.decl "m0" .unknown (some e)]),
  ("partiallyDestroyed", fun p =>
    let fits (sd : StructDecl) := sd.deinit.isSome && sd.fields.any (·.2 matches .struct _)
    let (sd, p) : StructDecl × Program := match p.structs.find? fits with
      | some sd => (sd, p)
      | none =>
        let inner := plainStruct "M1" [("a", .int)]
        let outer := { plainStruct "M0" [("a", .struct "M1")] with deinit := some [.pass] }
        (outer, addStruct (addStruct p inner) outer)
    match sd.fields.find? (·.2 matches .struct _) with
    | some (f, _) => atEnd p [.decl "m0" .unknown (some (value p (.struct sd.name))),
        .decl "m1" .unknown (some (.transfer (.field (.var "m0") f)))]
    | none => p)]

/-- `prog` with the function `fd`, whose parameters in brackets and claims
are `sig`, added before `main`. -/
def addOpen (prog : Program) (fd : FunDecl) (sig : CtSig) : Program :=
  let p := addFun prog fd
  { p with signatures := p.signatures ++ [(fd.name, sig)] }

/-- `prog` with the constant `mc` of the value `e` before all else. -/
def addConstant (prog : Program) (e : Expr) : Program :=
  { prog with constants := ⟨none, "mc", {}, .unknown, some e, 0⟩ :: prog.constants }

/-- The parameter `n: Int` in brackets, with the default value `d`. -/
def intParam (n : Name) (d : Option Expr := none) : CtParam := { name := n, bounds := ["Int"], default := d }

/-- The compile-time code that makes the program rejected with each class
that only such code has (#1814). -/
def comptimeCode : List (String × (Program → Program)) := [
  ("unprovenConstraint", fun p =>
    let call (f : Name) (n : Expr) : Stmt := .expr (.callValue .unknown (.place (.index (.var f) n)) [])
    let claims := [.binary .gt (.place (.var "n")) (.int 0)]
    let p := addOpen p ⟨"mf", [], .noneType, [.pass], none, false⟩ { params := [intParam "n"], claims }
    let p := addFun p ⟨"mg", [], .noneType, [call "mf" (.place (.var "n"))], none, false⟩
    let p := { p with generics := p.generics ++ [("mg", [("n", ["Int"])])] }
    atEnd p [call "mg" (.int 1)]),
  ("notMaterializable", fun p =>
    atEnd (addConstant p (.list .unknown [.int 1, .int 2])) [.decl "m0" .unknown (some (.place (.var "mc")))]),
  ("failedEvaluation", fun p =>
    let body : List Stmt := [.decl "m0" (.list .int) (some (.list .unknown [.int 1])),
      .ret (some (.place (.index (.var "m0") (.place (.var "h")))))]
    let p := addFun p ⟨"mf", [⟨.read, "h", .int⟩], .int, body, none, false⟩
    atEnd (addConstant p (.call "mf" [.int 5])) [.print [.place (.var "mc")]]),
  ("transferFromConstant", fun p =>
    atEnd (addConstant p (.int 3)) [.decl "m0" .unknown (some (.transfer (.var "mc")))]),
  ("invalidParameter", fun p => addOpen p ⟨"mf", [], .noneType, [.pass], none, false⟩
    { params := [intParam "n" (some (.int 1)), intParam "m"] })]

/-- Every mutation, with the class of the rejection it makes. -/
def mutations : List (String × (Program → Program)) :=
  inMain ++ calls ++ bodies ++ generics ++ structs ++ comptimeCode ++ decorated ++ [
  ("invalidCapture", fun p => atEnd p (captureOf [movedImm])),
  ("notCaptured", fun p => atEnd p (captureOf []))]

/-- The rejection of the program `prog` as parsed, whose compile-time code, if
it has any, is read first. -/
def rejection? (prog : Program) : Option Check.Rejection :=
  let checked (p : Program) : Option Check.Rejection := match Check.checkProgram (Parse.inferRaw p) with
    | .ok _ => none
    | .error r => some r
  if !Comptime.usesComptime prog && !nests prog then checked prog else
  match Comptime.expand (fun _ => none) prog with
  | .ok p => checked p
  | .error (.rejected r) => some r
  | .error (.outside _) => none

end MojoGrimoireGen.Reject
