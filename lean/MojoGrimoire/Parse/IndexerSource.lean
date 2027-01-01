import MojoGrimoire.Parse.CallNames
import MojoGrimoire.Parse.InputSource

/-!
The values that stand for an index (#2047), as declarations in the language itself: the
trait `Indexer`, whose one method `__mlir_index__` gives the index as the machine has it,
of the type `__mlir_type.index`, and the function `index`, which gives it as an `Int`. The other
types are those of inline MLIR (#2505): `_MlirOther` has every value of MLIR that is no index, and
`_MlirHeld` is what the variable of a loop over indices has.

A list, an array or a view asks a value of a program's own type for its index twice, once
to test the bounds and once to find the element. A text and a `range` ask once.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The trait `Indexer`, the type of what its method gives, and what reads it. -/
def indexerSource : String := "
@fieldwise_init
struct _MlirIndex(TrivialRegisterPassable):
    var _value: Int

trait Indexer:
    def __mlir_index__(self) -> _MlirIndex: ...

def _index_value(index: _MlirIndex) -> Int:
    return index._value

def _one_index[T: Indexer](idx: T, /) -> Int:
    return _index_value(idx.__mlir_index__())

def _element_index[T: Indexer](idx: T) -> Int:
    var _tested = idx.__mlir_index__()
    return _index_value(idx.__mlir_index__())
"

/-- The other types of inline MLIR (#2505). -/
def mlirSource : String := "
@fieldwise_init
struct _MlirOther(TrivialRegisterPassable):
    pass

@fieldwise_init
struct _MlirHeld(TrivialRegisterPassable):
    var _index: _MlirIndex

def _held_index(held: _MlirHeld) -> _MlirIndex:
    return held._index
"

/-- The function `index` of the prelude. -/
def indexSource : String := "
def index[T: Indexer](idx: T, /) -> Int:
    return _index_value(idx.__mlir_index__())
"

/-- What follows the `]` that closes the `depth` open brackets before the tokens. -/
def afterBrackets : Nat → List Token → List Token
  | 0, ts => ts
  | _, [] => []
  | depth + 1, t :: ts =>
    afterBrackets (if t.tok == .sym "[" then depth + 2 else if t.tok == .sym "]" then depth else depth + 1) ts

/-- Whether the tokens call `f` with brackets, as `index[Int](3)` does. -/
def callsApplied (f : Name) : List Token → Bool
  | a :: b :: ts => a.tok == .ident f && b.tok == .sym "[" && (afterBrackets 1 ts).head?.any (·.tok == .sym "(") ||
      callsApplied f (b :: ts)
  | _ => false

/-- Whether the tokens name `f` where it may be a value, and nowhere bind that name. -/
def namesFunction (f : Name) (toks : List Token) : Bool :=
  let uses := (((⟨.newline, 0⟩ : Token) :: toks).zip (toks.zip (toks.drop 1))).filter (·.2.1.tok == .ident f)
  let binds (before after : Tok) : Bool := [.sym ":", .sym "=", .ident "in"].contains after ||
    ["var", "ref", "for", "comptime", "def", "read", "mut", "deinit", "import", "as"].any (before == .ident ·)
  uses.any (·.1.tok != .sym ".") && !uses.any fun (a, _, c) => binds a.tok c.tok

/-- How often the program `prog`, with the tokens `toks`, gives the name `f` a meaning, at least: as what a word declares, as
a parameter or a variable with a type, or as a target of several. A member of a type gives it none. -/
def timesBound (prog : Program) (toks : List Token) (f : Name) : Nat :=
  let members := (prog.structs.flatMap fun sd => sd.methods.map (·.name) ++ sd.fields.map (·.1)) ++
    (prog.constants.filter (·.owner.isSome)).map (·.name)
  let around := (((⟨.newline, 0⟩ : Token) :: toks).zip (toks.zip (toks.drop 1))).filter (·.2.1.tok == .ident f)
  (· - members.count f) <| around.countP fun (a, _, c) =>
    ["var", "ref", "for", "comptime", "def", "struct", "trait", "read", "imm", "mut", "deinit", "out", "import", "as"].any (a.tok == .ident ·) ||
      c.tok == .ident "in" || c.tok == .sym ":" && ["(", ",", "["].any (a.tok == .sym ·) ||
      c.tok == .sym "=" && [.sym ",", .newline].contains a.tok

/-- Whether the name `f` is the one that the parser gives a type of one lane of `Int`, such as `Scalar[DType.int]`. -/
def namesIntLane (f : Name) : Bool := (VectorTy.ofName? f).any (·.ty == .num (.int .int))

/-- The names of `Int` in the whole of the program `prog`, with the tokens `toks`: `Int` itself if nothing takes the name, and
each constant of the file that stands for one of them, when its name has no other meaning. -/
def indexNumberNames (toks : List Token) (prog : Program) : List Name :=
  let own := prog.structs.map (·.name) ++ prog.funs.map (·.name) ++ prog.constants.map (·.name) ++ prog.imported
  let start := if own.contains "Int" || timesBound prog toks "Int" > 0 then [] else ["Int"]
  prog.constants.foldl (init := start) fun names c => match c.value with
    | some (.place (.var x)) =>
      if c.owner.isNone && c.sig.params.isEmpty && (names.contains x || namesIntLane x) && timesBound prog toks c.name == 1 then c.name :: names else names
    | _ => names

/-- The program `prog`, with the tokens `toks`, where each call `Int(mlir_value=i)` is the number of the index `i`. What a
name means tells: one that has that meaning only in a part of the program is read with its scope
(`MojoGrimoire.Comptime.namedIndexValue?`). -/
def withIndexValues (toks : List Token) (prog : Program) : Program :=
  if !toks.any (·.tok == .ident "mlir_value") then prog else
  let names := indexNumberNames toks prog
  let value (e : Expr) : Expr := match e with
    | .call f [a] => match splitKeyword a with
      | (some "mlir_value", i) => if names.contains f || namesIntLane f then .call mlirValueOf [i] else e
      | _ => e
    | e => e
  mapConstants (mapFuns prog (FunDecl.mapIn id value)) value

/-- The program `prog`, parsed from the tokens `toks`, with the declarations of
`indexerSource` and of `indexSource` after its own if it writes a name of theirs that it
does not declare. -/
def withIndexer (toks : List Token) (prog : Program) : Program :=
  let prog := withIndexValues toks prog
  let own := prog.structs.map (·.name) ++ prog.funs.map (·.name) ++
    prog.constants.map (·.name)
  let calls := !own.contains "index" && toks.any (·.tok == .ident "index") &&
    (callsApplied "index" toks || namesFunction "index" toks || prog.funs.any fun fd => (Stmt.blockCallNames fd.body).contains "index")
  let names (p : Name → Bool) := toks.any fun t => match t.tok with
    | .ident x => p x
    | _ => false
  let inlined := names fun x => x == machineIndexName || x == otherMlirName || x == "mlir_value" || isMlirName x
  let named := inlined || names fun x => x == "Indexer" || x == "__mlir_index__"
  if own.contains "Indexer" || !(calls || named) then prog else
  let with_ (source : String) (prog : Program) : Program :=
    match parseRaw source with
    | .error _ => prog
    | .ok lib => withDeclarations prog lib
  let prog := with_ indexerSource prog
  let prog := if inlined then with_ mlirSource prog else prog
  if own.contains "index" then prog else with_ indexSource prog

/-- The index `e` of the type `u` as an `Int`, if it is a value of a type of the program,
or of a parameter, that stands for one: what `f` gives of it. -/
def indexedBy (prog : Program) (f : Name) (r : Expr × Option Ty) : Expr :=
  match r.2 with
  | some t@(.struct _) =>
    if (findFun prog f).isSome && conformsTo prog t "Indexer" then .call f [r.1] else r.1
  | _ => r.1

end MojoGrimoire.Parse
